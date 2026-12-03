import DeltaLean.Halo2.Soundness
import DeltaLean.NonInterference

/-!
# Checking exported constraint systems: the tools

`DeltaLean/Export/` holds constraint systems exported from the Rust code by
`halo2_proofs/src/plonk/fingerprint/delta_lean.rs`, and `DeltaLean/Export/Checks.lean` checks the
model's hypotheses on them by kernel computation (`decide +kernel`, never `native_decide`). This
file has what those checks use, for any constraint system:

* `CS.k1b`, `CS.k2b`, `CS.k3b`, `CS.wfb`: (K1)–(K3) and `CS.WF` as Boolean functions, and their
  soundness (`CS.K1_of_k1b`, …);
* `Expr.relabel`, which renumbers fixed columns and selectors: the hand transcription in
  `DeltaLean/Runtime.lean` numbers `q_flex`, `q_hash` and the slot's selectors from 0;
* **conservativity** (the paper's eq. (1)): if `A`'s gates and lookups are among `B`'s, both have
  the same usable rows, and `B`'s copy permutation keeps each cycle of `A`'s within one of its own,
  then `Halo2Rel` for `B` gives `Halo2Rel` for `A` on the same witness and the same hidden columns
  (`halo2Rel_of_extends`); and the relation of a system that reads no hidden column doesn't depend
  on them (`halo2Rel_hidden`);
* row ranges, and the layout they define (`rangeLayout`), for the layout facts: `Runtime.Placed`
  follows from a Boolean check (`placed_of_placedb`).
-/

open Polynomial

namespace DeltaLean

deriving instance DecidableEq for Expr
deriving instance DecidableEq for Col
deriving instance DecidableEq for Lookup

variable {F : Type*} [Field F] {m : ℕ}

/-! ## (K1)–(K3) and `CS.WF` by computation -/

namespace CS

/-- (K1) as a Boolean function. -/
def k1b (cs : CS F m) : Bool :=
  cs.gates.all (fun g => decide (g.hdeg ≤ 1)) &&
    cs.lookups.all fun l => l.inputs.all fun e => decide (e.hdeg ≤ 1)

/-- (K2) as a Boolean function. -/
def k2b (cs : CS F m) : Bool :=
  cs.gates.all (fun g => g.rot0) && cs.lookups.all fun l => l.inputs.all fun e => e.rot0

/-- (K3) as a Boolean function. -/
def k3b (cs : CS F m) : Bool :=
  cs.perm.all (fun s => s.all fun c => c.isHidden == false) &&
    cs.lookups.all fun l => l.table.all fun e => e.hdeg == 0

/-- `CS.WF` as a Boolean function. -/
def wfb (cs : CS F m) : Bool :=
  cs.gates.all (fun g => g.round1) && cs.lookups.all fun l =>
    l.inputs.length == l.table.length &&
      (l.inputs.all (fun e => e.round1) && l.table.all fun e => e.round1)

/-- No gate, lookup expression or permutation column involves a hidden column. -/
def hiddenFree (cs : CS F m) : Bool :=
  cs.gates.all (fun g => g.hdeg == 0) &&
    (cs.lookups.all (fun l => l.inputs.all (fun e => e.hdeg == 0) && l.table.all fun e => e.hdeg == 0) &&
      cs.perm.all fun s => s.all fun c => c.isHidden == false)

omit [Field F] in
theorem K1_of_k1b {cs : CS F m} (h : cs.k1b = true) : K1 cs := by
  simp only [k1b, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

omit [Field F] in
theorem K2_of_k2b {cs : CS F m} (h : cs.k2b = true) : K2 cs := by
  simp only [k2b, Bool.and_eq_true, List.all_eq_true] at h
  exact h

omit [Field F] in
theorem K3_of_k3b {cs : CS F m} (h : cs.k3b = true) : K3 cs := by
  simp only [k3b, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h

omit [Field F] in
theorem WF_of_wfb {cs : CS F m} (h : cs.wfb = true) : cs.WF := by
  simp only [wfb, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact ⟨h.1, fun l hl => h.2 l hl⟩

end CS

/-! ## Renumbering columns -/

namespace Expr

/-- `e` with fixed column `c` renumbered `fx c` and selector `s` renumbered `sl s`. -/
def relabel (fx sl : ℕ → ℕ) : Expr F m → Expr F m
  | .const c => .const c
  | .selector s => .selector (sl s)
  | .fixed c r => .fixed (fx c) r
  | .advice c r => .advice c r
  | .inst c r => .inst c r
  | .hidden j r => .hidden j r
  | .known k => .known k
  | .permuted k r => .permuted k r
  | .product k r => .product k r
  | .neg a => .neg (a.relabel fx sl)
  | .add a b => .add (a.relabel fx sl) (b.relabel fx sl)
  | .mul a b => .mul (a.relabel fx sl) (b.relabel fx sl)
  | .scale a c => .scale (a.relabel fx sl) c

/-- Renumbering columns doesn't change the value with the program at zero. -/
theorem cwhz_relabel (fx sl : ℕ → ℕ) : ∀ e : Expr F m, (e.relabel fx sl).cwhz = e.cwhz := by
  intro e
  induction e with
  | neg a ih => simp only [relabel, cwhz, ih]
  | add a b iha ihb => simp only [relabel, cwhz, iha, ihb]
  | mul a b iha ihb => simp only [relabel, cwhz, iha, ihb]
  | scale a c ih => simp only [relabel, cwhz, ih]
  | _ => rfl

/-- Every query is at a rotation of at most `k`. -/
def rotLe (k : ℤ) : Expr F m → Bool
  | .fixed _ r | .advice _ r | .inst _ r | .hidden _ r | .permuted _ r | .product _ r =>
    decide (r ≤ k)
  | .neg a | .scale a _ => a.rotLe k
  | .add a b | .mul a b => a.rotLe k && b.rotLe k
  | .const _ | .selector _ | .known _ => true

/-- Some product factor of `e` is a selector, which switches `e` off where it is 0. -/
def hasSel : Expr F m → Bool
  | .selector _ => true
  | .mul a b => a.hasSel || b.hasSel
  | _ => false

/-- Every fixed column `e` reads satisfies `okF`, and every selector `okS`. -/
def readsOnly (okF okS : ℕ → Bool) : Expr F m → Bool
  | .fixed c _ => okF c
  | .selector s => okS s
  | .neg a | .scale a _ => a.readsOnly okF okS
  | .add a b | .mul a b => a.readsOnly okF okS && b.readsOnly okF okS
  | .const _ | .advice _ _ | .inst _ _ | .hidden _ _ | .known _ | .permuted _ _
  | .product _ _ => true

/-- An expression with no hidden query has the same value whatever the hidden columns hold. -/
theorem eval_hidden_of_hdeg (ρ : Env F m) (h : Fin m → ℤ → F) :
    ∀ e : Expr F m, e.hdeg = 0 → e.eval { ρ with hidden := h } = e.eval ρ := by
  intro e
  induction e with
  | hidden _ _ => intro hd; simp [hdeg] at hd
  | neg a ih => intro hd; simp only [hdeg] at hd; simp only [eval, ih hd]
  | add a b iha ihb =>
    intro hd
    simp only [hdeg] at hd
    have ha : a.hdeg ≤ max a.hdeg b.hdeg := le_max_left _ _
    have hb : b.hdeg ≤ max a.hdeg b.hdeg := le_max_right _ _
    simp only [eval, iha (by omega), ihb (by omega)]
  | mul a b iha ihb =>
    intro hd
    simp only [hdeg] at hd
    simp only [eval, iha (by omega), ihb (by omega)]
  | scale a c ih => intro hd; simp only [hdeg] at hd; simp only [eval, ih hd]
  | _ => intro _; rfl

end Expr

/-! ## Conservativity -/

/-- If `A`'s gates are among `B`'s, `B`'s gates holding gives `A`'s. -/
theorem gatesHold_of_subset (A B : CS F m) (hg : ∀ g ∈ A.gates, g ∈ B.gates) (I : Index F)
    (inst : ℕ → F[X]) (hidden : Fin m → F[X]) (advice : ℕ → F[X]) :
    GatesHold B I inst hidden advice → GatesHold A I inst hidden advice :=
  fun h g hgA j hj => h g (hg g hgA) j hj

/-- If `A`'s lookups are among `B`'s, `B`'s lookups holding gives `A`'s. -/
theorem lookupsHold_of_subset (A B : CS F m) (hl : ∀ l ∈ A.lookups, l ∈ B.lookups) (I : Index F)
    (inst : ℕ → F[X]) (u : ℕ) (hidden : Fin m → F[X]) (advice : ℕ → F[X]) :
    LookupsHold B I inst u hidden advice → LookupsHold A I inst u hidden advice :=
  fun h l hlA i hi => h l (hl l hlA) i hi

/-- If `e` maps each of `A`'s permutation cells to a cell of `B` in the same column and row, and
`B`'s copy permutation keeps each cycle of `A`'s within one of its own, `B`'s copy constraints
give `A`'s. -/
theorem copiesHold_of_embedding (A B : CS F m) (I : Index F) (inst : ℕ → F[X]) (uA uB : ℕ)
    (σA : Equiv.Perm (PermCell A uA)) (σB : Equiv.Perm (PermCell B uB))
    (e : PermCell A uA → PermCell B uB) (hcol : ∀ x, permCol B (e x).1 = permCol A x.1)
    (hrow : ∀ x, ((e x).2 : ℕ) = x.2) (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (e x) (e y))
    (hidden : Fin m → F[X]) (advice : ℕ → F[X]) :
    CopiesHold B I inst uB σB hidden advice → CopiesHold A I inst uA σA hidden advice := by
  intro h x y hxy
  have key : ∀ z : PermCell A uA, permVal A I inst hidden advice z.1 z.2 =
      permVal B I inst hidden advice (e z).1 (e z).2 := by
    intro z
    simp only [permVal, hcol, hrow]
  rw [key x, key y]
  exact h _ _ (hσ x y hxy)

/-- **Conservativity.** Let `A`'s gates and lookups be among `B`'s, with the same rotation of the
last usable row, and let `e` map `A`'s permutation cells to `B`'s cells in the same column and
row, with `B`'s copy permutation keeping each cycle of `A`'s within one of its own. Then every
witness in `B`'s relation, with any assignment of the hidden columns, is in `A`'s relation. Both
relations are taken with the same key `I`: `B`'s key holds `A`'s fixed and selector columns. -/
theorem halo2Rel_of_extends (A B : CS F m) (hg : ∀ g ∈ A.gates, g ∈ B.gates)
    (hl : ∀ l ∈ A.lookups, l ∈ B.lookups) (hlast : A.lastRot = B.lastRot) (I : Index F)
    (inst : ℕ → F[X]) (σA : Equiv.Perm (PermCell A (usableRows A I)))
    (σB : Equiv.Perm (PermCell B (usableRows B I)))
    (e : PermCell A (usableRows A I) → PermCell B (usableRows B I))
    (hcol : ∀ x, permCol B (e x).1 = permCol A x.1) (hrow : ∀ x, ((e x).2 : ℕ) = x.2)
    (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (e x) (e y)) (hidden : Fin m → F[X])
    (advice : ℕ → F[X]) :
    Halo2Rel B I inst σB hidden advice → Halo2Rel A I inst σA hidden advice := by
  rintro ⟨hG, hC, hL⟩
  have hu : usableRows A I = usableRows B I := by simp only [usableRows, hlast]
  refine ⟨gatesHold_of_subset A B hg I inst hidden advice hG,
    copiesHold_of_embedding A B I inst _ _ σA σB e hcol hrow hσ hidden advice hC, ?_⟩
  rw [hu]
  exact lookupsHold_of_subset A B hl I inst _ hidden advice hL

theorem rowEnv_hidden (I : Index F) (inst : ℕ → F[X]) (hidden hidden' : Fin m → F[X])
    (advice : ℕ → F[X]) (j : ℕ) :
    rowEnv I inst hidden' advice j =
      { rowEnv I inst hidden advice j with hidden := (rowEnv I inst hidden' advice j).hidden } :=
  rfl

theorem eval_rowEnv_hidden (I : Index F) (inst : ℕ → F[X]) (hidden hidden' : Fin m → F[X])
    (advice : ℕ → F[X]) (j : ℕ) (e : Expr F m) (he : e.hdeg = 0) :
    e.eval (rowEnv I inst hidden' advice j) = e.eval (rowEnv I inst hidden advice j) := by
  rw [rowEnv_hidden I inst hidden hidden' advice j]
  exact Expr.eval_hidden_of_hdeg _ _ e he

theorem getD_mem_or {α : Type*} (d : α) (l : List α) (i : ℕ) :
    l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact Or.inr rfl
  | some a => exact Or.inl (List.mem_of_getElem? h)

/-- **A system that reads no hidden column** has a relation that doesn't depend on them. -/
theorem halo2Rel_hidden (A : CS F m) (hA : A.hiddenFree = true) (I : Index F)
    (inst : ℕ → F[X]) (σ : Equiv.Perm (PermCell A (usableRows A I)))
    (hidden hidden' : Fin m → F[X]) (advice : ℕ → F[X]) :
    Halo2Rel A I inst σ hidden advice ↔ Halo2Rel A I inst σ hidden' advice := by
  simp only [CS.hiddenFree, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hA
  obtain ⟨hg, hl, hp⟩ := hA
  have hev : ∀ e : Expr F m, e.hdeg = 0 → ∀ j,
      e.eval (rowEnv I inst hidden' advice j) = e.eval (rowEnv I inst hidden advice j) :=
    fun e he j => eval_rowEnv_hidden I inst hidden hidden' advice j e he
  have hgates : GatesHold A I inst hidden advice ↔ GatesHold A I inst hidden' advice := by
    constructor
    · intro h g hgm j hj
      rw [hev g (hg g hgm) j]
      exact h g hgm j hj
    · intro h g hgm j hj
      rw [← hev g (hg g hgm) j]
      exact h g hgm j hj
  have htup : ∀ l ∈ A.lookups, ∀ j,
      rowTuple I inst hidden' advice l.inputs j = rowTuple I inst hidden advice l.inputs j ∧
        rowTuple I inst hidden' advice l.table j = rowTuple I inst hidden advice l.table j :=
    fun l hlm j => ⟨List.map_congr_left fun e he => hev e ((hl l hlm).1 e he) j,
      List.map_congr_left fun e he => hev e ((hl l hlm).2 e he) j⟩
  have hlook : LookupsHold A I inst (usableRows A I) hidden advice ↔
      LookupsHold A I inst (usableRows A I) hidden' advice := by
    constructor
    · intro h l hlm i hi
      obtain ⟨i', hi', he⟩ := h l hlm i hi
      exact ⟨i', hi', by rw [(htup l hlm i).1, (htup l hlm i').2]; exact he⟩
    · intro h l hlm i hi
      obtain ⟨i', hi', he⟩ := h l hlm i hi
      exact ⟨i', hi', by rw [← (htup l hlm i).1, ← (htup l hlm i').2]; exact he⟩
  have hcol : ∀ c, (permCol A c).isHidden = false := by
    intro c
    rcases getD_mem_or (Col.advice 0) A.perm.flatten c with h | h
    · obtain ⟨s, hs, hc⟩ := List.mem_flatten.1 h
      exact hp s hs _ hc
    · simp only [permCol, h, Col.isHidden]
  have hpv : ∀ c j, permVal A I inst hidden' advice c j = permVal A I inst hidden advice c j :=
    fun c j => hev _ (Col.hdeg_query _ (hcol c)) j
  have hcopy : CopiesHold A I inst (usableRows A I) σ hidden advice ↔
      CopiesHold A I inst (usableRows A I) σ hidden' advice := by
    unfold CopiesHold
    simp only [hpv]
  unfold Halo2Rel
  rw [hgates, hcopy, hlook]

/-! ## Row ranges and the layouts they define -/

/-- Row `i` lies in one of the ranges `[a, b)`. -/
def inRanges (rs : List (ℕ × ℕ)) (i : ℤ) : Bool :=
  rs.any fun r => decide ((r.1 : ℤ) ≤ i) && decide (i < r.2)

/-- Every range of `rs` lies inside one of the ranges `as`. -/
def rangesSub (rs as : List (ℕ × ℕ)) : Bool :=
  rs.all fun r => as.any fun a => decide (a.1 ≤ r.1) && decide (r.2 ≤ a.2)

/-- The ranges one row later. -/
def shiftRanges (rs : List (ℕ × ℕ)) : List (ℕ × ℕ) := rs.map fun r => (r.1 + 1, r.2 + 1)

theorem inRanges_of_rangesSub {rs as : List (ℕ × ℕ)} (h : rangesSub rs as = true) {i : ℤ}
    (hi : inRanges rs i = true) : inRanges as i = true := by
  simp only [rangesSub, inRanges, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h hi ⊢
  obtain ⟨r, hr, h1, h2⟩ := hi
  obtain ⟨a, ha, h3, h4⟩ := h r hr
  exact ⟨a, ha, by omega, by omega⟩

theorem inRanges_shift {rs : List (ℕ × ℕ)} {i : ℤ} (h : inRanges rs i = true) :
    inRanges (shiftRanges rs) (i + 1) = true := by
  simp only [shiftRanges, inRanges, List.any_map, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Function.comp_def] at h ⊢
  obtain ⟨r, hr, h1, h2⟩ := h
  exact ⟨r, hr, by push_cast; omega, by push_cast; omega⟩

/-- The layout in which fixed column `c` is 1 on the rows `fixedRows c` and 0 elsewhere,
selector `s` likewise on `selRows s`, and the active rows and the runtime's cells are the ranges
`active` and `cells`. -/
def rangeLayout (fixedRows selRows : ℕ → List (ℕ × ℕ)) (active cells : List (ℕ × ℕ)) :
    Layout F where
  fixed c i := if inRanges (fixedRows c) i = true then 1 else 0
  selector s i := if inRanges (selRows s) i = true then 1 else 0
  active := {i | inRanges active i = true}
  cells := {i | inRanges cells i = true}

/-- The rows where a switch is on, in a `rangeLayout`. -/
def switchRows (fixedRows selRows : ℕ → List (ℕ × ℕ)) : Switch → List (ℕ × ℕ)
  | .fixed q => fixedRows q
  | .selector s => selRows s

/-- `Runtime.Placed` for a `rangeLayout`, as a Boolean function: every switch is on only within
the active rows, an active row and the row after it are cells, and so are the rows of the
copies. -/
def placedb (rt : Runtime F m) (fixedRows selRows : ℕ → List (ℕ × ℕ))
    (active cells : List (ℕ × ℕ)) : Bool :=
  rt.switches.all (fun sw => rangesSub (switchRows fixedRows selRows sw) active) &&
    (rangesSub active cells && (rangesSub (shiftRanges active) cells &&
      rt.copies.all fun cc => inRanges cells cc.1.2 && inRanges cells cc.2.2))

theorem placed_of_placedb (rt : Runtime F m) (fixedRows selRows : ℕ → List (ℕ × ℕ))
    (active cells : List (ℕ × ℕ)) (h : placedb rt fixedRows selRows active cells = true) :
    rt.Placed (rangeLayout fixedRows selRows active cells) := by
  simp only [placedb, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hsw, hac, hsh, hcp⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro sw hswm i hi
    have hoff : inRanges (switchRows fixedRows selRows sw) i = false := by
      cases hr : inRanges (switchRows fixedRows selRows sw) i
      · rfl
      · exact absurd (inRanges_of_rangesSub (hsw sw hswm) hr) hi
    cases sw with
    | fixed q =>
      simp only [switchRows] at hoff
      simp [Switch.value, rangeLayout, hoff]
    | selector s =>
      simp only [switchRows] at hoff
      simp [Switch.value, rangeLayout, hoff]
  · intro i hi
    exact ⟨inRanges_of_rangesSub hac hi, inRanges_of_rangesSub hsh (inRanges_shift hi)⟩
  · intro cc hcc
    exact hcp cc hcc

end DeltaLean
