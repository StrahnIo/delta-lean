import DeltaLean.RuntimeDEA
import DeltaLean.HostSound

/-!
# The paper's runtime on halo2, with halo2's soundness proved

`RuntimeDEA.lean` proves the runtime of `NonInterference.lean` (the engine's flex rows next to a
host) sound and complete, on that file's model: rows are integers and the runtime's constraints
apply on every row. halo2's relation (`Halo2Rel`), whose knowledge soundness `DeltaLean/Halo2/`
proves, is about polynomials: gates on the domain's rows, lookups and copies on its usable rows.
This file ties the two together, so that halo2's proved soundness gives the program's.

* `rowsOf`, `hiddenRows`: the rows a prover's polynomials hold. The advice is read on the whole
  domain. The program is read on the usable rows only: the fork blinds the hidden columns on the
  last rows (program hiding), and those values are not the program's.
* `Halo2Runtime`: what places a runtime in a halo2 system `B` and its key. For the measured system
  most of it is decided; the rest are facts about the key: its switch columns are the layout's
  (`KeyLayout`), its table rows are in the runtime's table, and its copy permutation joins the
  copies the runtime's region makes (`Joins`).
* `Halo2Runtime.sat`, `Halo2Runtime.runsWith`: **halo2's relation gives the runtime's constraints
  next to the host**, with no condition on the program: the runtime's constraints hold on the
  rows, and every PORT cell holds its port's value.
* `Halo2Runtime.knowledgeSound`: so a proof system knowledge-sound for `Halo2Rel` is
  knowledge-sound for the program's relation, for every confined program (`runtime_sound`).
* `Export.Zuring.runtime_knowledgeSound`: for the measured system, with halo2's soundness proved.
  Except on a `halo2Error` fraction of the challenges, the fork's verifier accepts only provers
  whose advice satisfies stock Orchard's constraints and whose program, if confined, accepts the
  advice's port values.
-/

open Classical
open Polynomial
open Zcash.Arithmetic (Fp)

noncomputable section

namespace DeltaLean

variable {F : Type*} [Field F] {m : ℕ}

/-! ## Rows, read off polynomials -/

/-- The rows of polynomial columns `p` on halo2's domain: row `i` holds `p c` at `ω^i`, for
`0 ≤ i < n`, and 0 off the domain. -/
def rowsOf (I : Index F) (p : ℕ → F[X]) : ℕ → ℤ → F :=
  fun c i => if 0 ≤ i ∧ i < I.n then (p c).eval (I.omega ^ i.toNat) else 0

/-- The program the hidden columns hold: their values on the first `u` rows, the usable rows, and 0
elsewhere. The rows after them hold the fork's blinding. -/
def hiddenRows (I : Index F) (u : ℕ) (h : Fin m → F[X]) : Fin m → ℤ → F :=
  fun j i => if 0 ≤ i ∧ i < u then (h j).eval (I.omega ^ i.toNat) else 0

theorem rowsOf_nat (I : Index F) (p : ℕ → F[X]) (c j : ℕ) (hj : j < I.n) :
    rowsOf I p c j = (p c).eval (I.omega ^ j) := by
  simp [rowsOf, hj]

theorem hiddenRows_nat (I : Index F) (u : ℕ) (h : Fin m → F[X]) (j : Fin m) (i : ℕ) (hi : i < u) :
    hiddenRows I u h j i = (h j).eval (I.omega ^ i) := by
  simp [hiddenRows, hi]

theorem hiddenRows_off (I : Index F) (u : ℕ) (h : Fin m → F[X]) (j : Fin m) (i : ℤ)
    (hi : ¬ (0 ≤ i ∧ i < u)) : hiddenRows I u h j i = 0 :=
  if_neg hi

omit [Field F] in
/-- A host trace merged with itself is itself. -/
theorem merge_self (L : Layout F) (h : ℕ → ℤ → F) : merge L h h = h := by
  funext c i
  simp [merge]

/-! ## One row, in both models -/

/-- **The layout's switch columns are the key's**: on every row of the domain, each fixed column
that `okF` allows, and each selector that `okS` allows, holds the key's polynomial's value at that
row. -/
structure KeyLayout (I : Index F) (L : Layout F) (okF okS : ℕ → Bool) : Prop where
  fixed : ∀ c, okF c = true → ∀ i : ℕ, i < I.n → L.fixed c i = (I.fixed c).eval (I.omega ^ i)
  selector : ∀ s, okS s = true → ∀ i : ℕ, i < I.n →
    L.selector s i = (I.selector s).eval (I.omega ^ i)

namespace Expr

/-- `e` reads only its row and the next, as the runtime model's rows do: advice and the fixed
columns `okF` allows at rotations 0 and 1, the selectors `okS` allows, hidden columns at rotation
0, and no instance, verifier-computed or later-round column. -/
def rowLocal (okF okS : ℕ → Bool) : Expr F m → Bool
  | .const _ => true
  | .selector s => okS s
  | .fixed c r => okF c && (r == 0 || r == 1)
  | .advice _ r => r == 0 || r == 1
  | .hidden _ r => r == 0
  | .inst _ _ | .known _ | .permuted _ _ | .product _ _ => false
  | .neg a | .scale a _ => a.rowLocal okF okS
  | .add a b | .mul a b => a.rowLocal okF okS && b.rowLocal okF okS

end Expr

/-- **A row-local expression has the same value in both models.** On a usable row `j` whose next
row is in the domain, with the layout's switch columns the key's, a row-local expression takes the
same value on the rows of the polynomials (`rowsOf`, `hiddenRows`) as halo2's row `j` gives it. -/
theorem eval_envAt_rowsOf (I : Index F) (inst : ℕ → F[X]) (hidden : Fin m → F[X])
    (advice : ℕ → F[X]) (L : Layout F) (okF okS : ℕ → Bool) (hkey : KeyLayout I L okF okS)
    (u j : ℕ) (hju : j < u) (hjn : j + 1 < I.n) :
    ∀ e : Expr F m, e.rowLocal okF okS = true →
      e.eval (envAt L (rowsOf I advice) (hiddenRows I u hidden) j) =
        e.eval (rowEnv I inst hidden advice j) := by
  have hj0 : j < I.n := by omega
  intro e
  induction e with
  | const _ => intro _; rfl
  | selector s =>
    intro h
    simp only [Expr.rowLocal] at h
    simp only [Expr.eval, envAt, rowEnv, round1Polys, Polys.env]
    exact hkey.selector s h j hj0
  | fixed c r =>
    intro h
    simp only [Expr.rowLocal, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hc, rfl | rfl⟩ := h
    · simp only [Expr.eval, envAt, rowEnv, round1Polys, Polys.env, add_zero, zpow_zero, mul_one]
      exact hkey.fixed c hc j hj0
    · simp only [Expr.eval, envAt, rowEnv, round1Polys, Polys.env, zpow_one, ← pow_succ]
      have := hkey.fixed c hc (j + 1) hjn
      push_cast at this
      exact this
  | advice c r =>
    intro h
    simp only [Expr.rowLocal, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · simp only [Expr.eval, envAt, rowEnv, round1Polys, Polys.env, add_zero, zpow_zero, mul_one]
      exact rowsOf_nat I advice c j hj0
    · simp only [Expr.eval, envAt, rowEnv, round1Polys, Polys.env, zpow_one, ← pow_succ]
      have := rowsOf_nat I advice c (j + 1) hjn
      push_cast at this
      exact this
  | inst _ _ => intro h; simp [Expr.rowLocal] at h
  | hidden k r =>
    intro h
    simp only [Expr.rowLocal, beq_iff_eq] at h
    subst h
    simp only [Expr.eval, envAt, rowEnv, round1Polys, Polys.env, add_zero, zpow_zero, mul_one]
    exact hiddenRows_nat I u hidden k j hju
  | known _ => intro h; simp [Expr.rowLocal] at h
  | permuted _ _ => intro h; simp [Expr.rowLocal] at h
  | product _ _ => intro h; simp [Expr.rowLocal] at h
  | neg a ih => intro h; simp only [Expr.rowLocal] at h; simp only [Expr.eval, ih h]
  | add a b iha ihb =>
    intro h
    simp only [Expr.rowLocal, Bool.and_eq_true] at h
    simp only [Expr.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    intro h
    simp only [Expr.rowLocal, Bool.and_eq_true] at h
    simp only [Expr.eval, iha h.1, ihb h.2]
  | scale a s ih => intro h; simp only [Expr.rowLocal] at h; simp only [Expr.eval, ih h]

/-! ## Copies -/

/-- **The copy permutation `σ` joins cells `(a, i)` and `(b, j)`**: they are cells of the
permutation, in one cycle. -/
def Joins (B : CS F m) {u : ℕ} (σ : Equiv.Perm (PermCell B u)) (a : Col m) (i : ℤ) (b : Col m)
    (j : ℤ) : Prop :=
  ∃ x y : PermCell B u, σ.SameCycle x y ∧ permCol B x.1 = a ∧ ((x.2 : ℕ) : ℤ) = i ∧
    permCol B y.1 = b ∧ ((y.2 : ℕ) : ℤ) = j

omit [Field F] in
theorem Joins.congr_row {B : CS F m} {u : ℕ} {σ : Equiv.Perm (PermCell B u)} {a b : Col m}
    {i j j' : ℤ} (h : Joins B σ a i b j) (hj : j = j') : Joins B σ a i b j' :=
  hj ▸ h

/-- Joined advice cells hold the same value, where halo2's copies hold. -/
theorem rowsOf_eq_of_joins (B : CS F m) (I : Index F) (inst : ℕ → F[X])
    (σ : Equiv.Perm (PermCell B (usableRows B I))) (hidden : Fin m → F[X]) (advice : ℕ → F[X])
    (hu : usableRows B I < I.n) (hC : CopiesHold B I inst (usableRows B I) σ hidden advice)
    {a b : ℕ} {i j : ℤ} (hab : Joins B σ (.advice a) i (.advice b) j) :
    rowsOf I advice a i = rowsOf I advice b j := by
  obtain ⟨x, y, hxy, hx1, hx2, hy1, hy2⟩ := hab
  have h := hC x y hxy
  simp only [permVal, hx1, hy1, Col.query, Expr.eval, rowEnv, round1Polys, Polys.env, zpow_zero,
    mul_one] at h
  subst hx2 hy2
  have hx := x.2.isLt
  have hy := y.2.isLt
  rw [rowsOf_nat I advice a x.2 (by omega), rowsOf_nat I advice b y.2 (by omega)]
  exact h

/-- Every copy of `cps`, between advice cells, is one of the copies `src` (each a column and a
row). -/
def copiesAmong (cps : List ((ℕ × ℤ) × (ℕ × ℤ))) (src : List ((Col m × ℕ) × (Col m × ℕ))) :
    Bool :=
  cps.all fun cc => src.any fun s =>
    s.1.1 == .advice cc.1.1 && (s.1.2 : ℤ) == cc.1.2 && s.2.1 == .advice cc.2.1 &&
      (s.2.2 : ℤ) == cc.2.2

omit [Field F] in
theorem joins_of_copiesAmong (B : CS F m) {u : ℕ} (σ : Equiv.Perm (PermCell B u))
    {cps : List ((ℕ × ℤ) × (ℕ × ℤ))} {src : List ((Col m × ℕ) × (Col m × ℕ))}
    (h : copiesAmong cps src = true) (hσ : ∀ s ∈ src, Joins B σ s.1.1 s.1.2 s.2.1 s.2.2) :
    ∀ cc ∈ cps, Joins B σ (.advice cc.1.1) cc.1.2 (.advice cc.2.1) cc.2.2 := by
  intro cc hcc
  simp only [copiesAmong, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨s, hs, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h cc hcc
  have hj := hσ s hs
  rw [h1, h2, h3, h4] at hj
  exact hj

/-! ## A runtime inside a halo2 system -/

/-- **A runtime placed in a halo2 system and its key.** The runtime `rt`, with layout `L` and port
wiring `W`, inside constraint system `B` with key `I`, instance `inst` and copy permutation `σ`:
* it passes its syntactic checks and sits in its layout (`wf`, `placed`, `base`), as
  non-interference needs;
* its gates and lookup inputs read only their row and the next, and the layout's switch columns
  they read are the key's (`reads`);
* its gates are `B`'s, and its lookup is one of `B`'s, whose table rows on the usable rows are in
  the runtime's table (`gates`, `lookup`);
* its active rows are usable (`window`, `usable`);
* `σ` joins the two cells of each of its copies, and each PORT cell to its port's host cell
  (`copies`, `ports`). -/
structure Halo2Runtime {np : ℕ} (B : CS F m) (rt : Runtime F m) (L : Layout F) (W : Wiring np)
    (I : Index F) (inst : ℕ → F[X]) (σ : Equiv.Perm (PermCell B (usableRows B I))) : Prop where
  wf : rt.wf = true
  placed : rt.Placed L
  base : ∃ t0 : List F, rt.inputs.map Expr.cwhz = t0.map some ∧ t0 ∈ rt.table
  reads : ∃ okF okS : ℕ → Bool, (∀ e ∈ rt.gates ++ rt.inputs, e.rowLocal okF okS = true) ∧
    KeyLayout I L okF okS
  gates : ∀ g ∈ rt.gates, g ∈ B.gates
  lookup : ∃ l ∈ B.lookups, l.inputs = rt.inputs ∧
    ∀ (hidden : Fin m → F[X]) (advice : ℕ → F[X]), ∀ i < usableRows B I,
      rowTuple I inst hidden advice l.table i ∈ rt.table
  window : ∀ i ∈ L.active, 0 ≤ i ∧ i < usableRows B I
  usable : usableRows B I < I.n
  copies : ∀ cc ∈ rt.copies, Joins B σ (.advice cc.1.1) cc.1.2 (.advice cc.2.1) cc.2.2
  ports : ∀ i q, W.portAt i = some q →
    Joins B σ (.advice (W.portCell q).1) (W.portCell q).2 (.advice rt.portCol) i

namespace Halo2Runtime

variable {np : ℕ} {B : CS F m} {rt : Runtime F m} {L : Layout F} {W : Wiring np} {I : Index F}
  {inst : ℕ → F[X]} {σ : Equiv.Perm (PermCell B (usableRows B I))}

/-- **halo2's relation gives the runtime's constraints**, on the rows of the advice and of the
program, with no condition on the program. On the active rows the gates are halo2's; elsewhere the
layout switches them off. On the usable rows the lookup is halo2's; elsewhere the program is 0 and
its inputs are the table's base row. The copies are halo2's. -/
theorem sat (hrt : Halo2Runtime B rt L W I inst σ) (hidden : Fin m → F[X]) (advice : ℕ → F[X])
    (h : Halo2Rel B I inst σ hidden advice) :
    rt.Sat L (rowsOf I advice) (hiddenRows I (usableRows B I) hidden) := by
  obtain ⟨hG, hC, hL⟩ := h
  obtain ⟨t0, ht0, ht0T⟩ := hrt.base
  obtain ⟨okF, okS, hloc, hkey⟩ := hrt.reads
  obtain ⟨l, hl, hin, htab⟩ := hrt.lookup
  have hu := hrt.usable
  have hwf := hrt.wf
  simp only [Runtime.wf, Bool.and_eq_true, List.all_eq_true] at hwf
  obtain ⟨⟨hgw, hinw⟩, -⟩ := hwf
  refine ⟨?_, ?_, ?_⟩
  · intro i g hgm
    by_cases hi : i ∈ L.active
    · obtain ⟨hi0, hiu⟩ := hrt.window i hi
      lift i to ℕ using hi0
      have hiu' : i < usableRows B I := by exact_mod_cast hiu
      rw [eval_envAt_rowsOf I inst hidden advice L okF okS hkey (usableRows B I) i hiu'
        (by omega) g (hloc g (List.mem_append_left _ hgm))]
      exact hG g (hrt.gates g hgm) i (by omega)
    · have hgf := hgw g hgm
      simp only [List.any_eq_true] at hgf
      obtain ⟨⟨⟨sw, hsw, hst⟩, -⟩, -⟩ := hgf
      exact Switch.eval_eq_zero L _ _ i sw g hst (hrt.placed.switch_off sw hsw i hi)
  · intro i
    by_cases hi : 0 ≤ i ∧ i < (usableRows B I : ℤ)
    · obtain ⟨hi0, hiu⟩ := hi
      lift i to ℕ using hi0
      have hiu' : i < usableRows B I := by exact_mod_cast hiu
      obtain ⟨i', hi', heq⟩ := hL l hl i hiu'
      have hmap : rt.inputs.map (fun e => e.eval (envAt L (rowsOf I advice)
          (hiddenRows I (usableRows B I) hidden) i)) = rowTuple I inst hidden advice l.inputs i := by
        rw [rowTuple, hin]
        exact List.map_congr_left fun e he => eval_envAt_rowsOf I inst hidden advice L okF okS
          hkey (usableRows B I) i hiu' (by omega) e (hloc e (List.mem_append_right _ he))
      rw [hmap, heq]
      exact htab hidden advice i' hi'
    · have hz : ∀ j, (envAt L (rowsOf I advice) (hiddenRows I (usableRows B I) hidden) i).hidden
          j 0 = 0 := fun j => by
        simp only [envAt, add_zero]
        exact hiddenRows_off I _ hidden j i hi
      have hmap := Expr.map_eval_of_cwhz _ hz rt.inputs t0 ht0 fun e he => (hinw e he).2
      rw [show (rt.inputs.map fun e => e.eval (envAt L (rowsOf I advice)
          (hiddenRows I (usableRows B I) hidden) i)) = rt.inputs.map (Expr.eval (envAt L
          (rowsOf I advice) (hiddenRows I (usableRows B I) hidden) i)) from rfl, hmap]
      exact ht0T
  · intro cc hcc
    exact rowsOf_eq_of_joins B I inst σ hidden advice hu hC (hrt.copies cc hcc)

/-- **halo2's relation gives the port wiring**: every PORT cell holds its port's value. -/
theorem ports_eq (hrt : Halo2Runtime B rt L W I inst σ) (hidden : Fin m → F[X])
    (advice : ℕ → F[X]) (h : Halo2Rel B I inst σ hidden advice) :
    ∀ i q, W.portAt i = some q → rowsOf I advice rt.portCol i = W.ports (rowsOf I advice) q :=
  fun i q hq =>
    (rowsOf_eq_of_joins B I inst σ hidden advice hrt.usable h.2.1 (hrt.ports i q hq)).symm

/-- **halo2's relation gives the runtime's constraints next to the host**, for any host relation
that `B`'s relation gives: the host trace and the runtime's cells are both the advice's rows, and
the program is the hidden columns' rows. -/
theorem runsWith (hrt : Halo2Runtime B rt L W I inst σ)
    (hostSat : (ℕ → F[X]) → (ℕ → ℤ → F) → Prop)
    (hhost : ∀ hidden advice, Halo2Rel B I inst σ hidden advice → hostSat inst (rowsOf I advice))
    (hidden : Fin m → F[X]) (advice : ℕ → F[X]) (h : Halo2Rel B I inst σ hidden advice) :
    rt.RunsWith L W hostSat (hiddenRows I (usableRows B I) hidden) inst (rowsOf I advice)
      (rowsOf I advice) := by
  refine ⟨hhost hidden advice h, ?_, hrt.ports_eq hidden advice h⟩
  show rt.Sat L (merge L (rowsOf I advice) (rowsOf I advice)) (hiddenRows I (usableRows B I) hidden)
  rw [merge_self]
  exact hrt.sat hidden advice h

/-- **The runtime is sound** (`runtime_sound`, with the base row `base` provides): with
confinement, the runtime's constraints next to a host trace are the program's on the ports. -/
theorem sound (hrt : Halo2Runtime B rt L W I inst σ) {X : Type*}
    (hostSat : X → (ℕ → ℤ → F) → Prop) (φ : Fin m → ℤ → F)
    (hconf : ∀ j i, i ∉ L.active → φ j i = 0) (x : X) (h r : ℕ → ℤ → F)
    (hrun : rt.RunsWith L W hostSat φ x h r) :
    hostSat x h ∧ rt.ProgAccepts L W φ (W.ports h) := by
  obtain ⟨t0, ht0, ht0T⟩ := hrt.base
  exact runtime_sound rt L W hostSat hrt.wf hrt.placed t0 ht0 ht0T φ hconf x h r hrun

/-- **Knowledge soundness for a runtime on halo2.** A proof system knowledge-sound for halo2's
relation with error `ε` (the fork's, `fork_knowledgeSound_halo2`) is knowledge-sound with error
`ε` for the program's relation: for every confined program in the hidden columns, the host's
relation and the program's on the ports. -/
theorem knowledgeSound [Fintype F] (hrt : Halo2Runtime B rt L W I inst σ)
    (hostSat : (ℕ → F[X]) → (ℕ → ℤ → F) → Prop)
    (hhost : ∀ hidden advice, Halo2Rel B I inst σ hidden advice → hostSat inst (rowsOf I advice))
    {ε : ℝ} (hks : KnowledgeSound (acceptFork B I inst)
      (fun P => Halo2Rel B I inst σ P.hidden P.advice) (fun P => P.Bounded I.n I.d) ε) :
    KnowledgeSound (acceptFork B I inst)
      (fun P => (∀ j i, i ∉ L.active → hiddenRows I (usableRows B I) P.hidden j i = 0) →
        hostSat inst (rowsOf I P.advice) ∧
          rt.ProgAccepts L W (hiddenRows I (usableRows B I) P.hidden) (W.ports (rowsOf I P.advice)))
      (fun P => P.Bounded I.n I.d) ε :=
  KnowledgeSound.mono (fun P _ hP hconf => hrt.sound hostSat
    (hiddenRows I (usableRows B I) P.hidden) hconf inst (rowsOf I P.advice) (rowsOf I P.advice)
    (hrt.runsWith hostSat hhost P.hidden P.advice hP)) hks

end Halo2Runtime

/-- A host's relation on host traces, for halo2: `h` is the rows of some advice that satisfies
the host's constraints `A` with every program (a host reads no hidden column). -/
def hostRel (A : CS F m) (I : Index F) (σA : Equiv.Perm (PermCell A (usableRows A I)))
    (inst : ℕ → F[X]) (h : ℕ → ℤ → F) : Prop :=
  ∃ advice : ℕ → F[X], rowsOf I advice = h ∧ ∀ φ, Halo2Rel A I inst σA φ advice

/-! ## The measured system -/

namespace Export.Zuring

/-- The fixed columns the runtime reads: `q_flex` and `q_hash` (`runtime_reads`). -/
def readFixed (c : ℕ) : Bool := c == qFlex || c == qHash

/-- The selectors the runtime reads: the slot's and `s_start` (`runtime_reads`). -/
def readSel (s : ℕ) : Bool := s == sInit || s == sWord || s == sLast || s == sFinal || s == sStart

/-- **The runtime reads only its row and the next**: its gates and lookup inputs query advice at
rotations 0 and 1, hidden columns at rotation 0, `q_flex` and `q_hash` at rotation 0 or 1, the
slot's selectors and `s_start`, and nothing else. -/
theorem runtime_rowLocal : ((gates.drop hostGates) ++
    (lookups.drop hostLookups).flatMap Lookup.inputs).all (Expr.rowLocal readFixed readSel) =
      true := by
  decide +kernel

/-- The runtime's lookup, the last of the measured system's (`runtime_lookups`). -/
def runtimeLookup : Lookup Fp 24 :=
  ⟨[DeltaLean.Engine.word, DeltaLean.Zuring.xIn s0x, DeltaLean.Zuring.yIn s0y twoInv].map
    (Expr.relabel modelFixed modelSel), [.fixed 0 0, .fixed 1 0, .fixed 2 0]⟩

theorem runtimeLookup_mem : runtimeLookup ∈ cs.lookups := by
  have h : runtimeLookup ∈ lookups.drop hostLookups := by
    rw [runtime_lookups]
    exact List.mem_singleton_self _
  exact List.mem_of_mem_drop h

/-- **The slot's copies are among the copies the runtime's region makes.** -/
theorem slotCopies_among : copiesAmong slotCopies runtimeCopies = true := by
  decide +kernel

/-- **Every PORT cell's copy is among the copies the runtime's region makes**: flex row `r`'s
PORT cell, from port `r mod 9`'s host cell. -/
theorem port_copies : (List.range flexRows).all (fun r => decide
    (((Col.advice (portCellN (r % ports)).1, (portCellN (r % ports)).2),
      ((Col.advice port : Col 24), flexStart + r)) ∈ runtimeCopies)) = true := by
  decide +kernel

theorem wiring_portAt (i : ℤ) : wiring.portAt i =
    if (flexStart : ℤ) ≤ i ∧ i < flexStart + flexRows then
      some ⟨(i - flexStart).toNat % ports, Nat.mod_lt _ (by decide)⟩ else none :=
  rfl

theorem wiring_portCell (q : Fin ports) :
    wiring.portCell q = ((portCellN q).1, ((portCellN q).2 : ℤ)) :=
  rfl

theorem runtime_portCol (T : Set (List Fp)) (c : List ((ℕ × ℤ) × (ℕ × ℤ))) :
    (runtime T c).portCol = port :=
  rfl

theorem runtime_copies (T : Set (List Fp)) (c : List ((ℕ × ℤ) × (ℕ × ℤ))) :
    (runtime T c).copies = c :=
  rfl

/-- **The key's copy permutation joins the cells of the slot's copies**, if it joins the copies
the runtime's region makes. -/
theorem runtime_copies_joins (T : Set (List Fp)) (I : Index Fp)
    (σ : Equiv.Perm (PermCell cs (usableRows cs I)))
    (hσ : ∀ s ∈ runtimeCopies, Joins cs σ s.1.1 s.1.2 s.2.1 s.2.2) :
    ∀ cc ∈ (runtime T slotCopies).copies,
      Joins cs σ (.advice cc.1.1) cc.1.2 (.advice cc.2.1) cc.2.2 := by
  rw [runtime_copies]
  exact joins_of_copiesAmong cs σ slotCopies_among hσ

/-- **The key's copy permutation joins every PORT cell to its port's host cell**, if it joins the
copies the runtime's region makes. -/
theorem wiring_joins (I : Index Fp) (σ : Equiv.Perm (PermCell cs (usableRows cs I)))
    (hσ : ∀ s ∈ runtimeCopies, Joins cs σ s.1.1 s.1.2 s.2.1 s.2.2) :
    ∀ i q, wiring.portAt i = some q →
      Joins cs σ (.advice (wiring.portCell q).1) (wiring.portCell q).2 (.advice port) i := by
  intro i q hq
  rw [wiring_portAt] at hq
  by_cases hi : (flexStart : ℤ) ≤ i ∧ i < flexStart + flexRows
  · rw [if_pos hi] at hq
    obtain rfl := Option.some.inj hq
    rw [wiring_portCell]
    have h0 : 0 ≤ i - (flexStart : ℤ) := by omega
    have hr : (((i - flexStart).toNat : ℕ) : ℤ) = i - flexStart := Int.toNat_of_nonneg h0
    have hlt : (i - flexStart).toNat < flexRows := by omega
    have hmem := List.all_eq_true.1 port_copies _ (List.mem_range.2 hlt)
    simp only [decide_eq_true_eq] at hmem
    have hi' : ((flexStart + (i - flexStart).toNat : ℕ) : ℤ) = i := by push_cast; omega
    exact (hσ _ hmem).congr_row hi'
  · rw [if_neg hi] at hq
    exact absurd hq (by simp)

/-- The runtime's active rows are usable rows, if the key's usable rows hold the runtime's
region. -/
theorem layout_window (I : Index Fp) (hrows : runtimeRows.2 ≤ usableRows cs I) :
    ∀ i ∈ layout.active, 0 ≤ i ∧ i < usableRows cs I := by
  intro i hi
  have h2 : (2034 : ℕ) ≤ usableRows cs I := hrows
  simp [layout, rangeLayout, activeRows, inRanges, flexStart, flexRows, hashStart, hashFinal]
    at hi
  omega

theorem runtime_gates_mem (T : Set (List Fp)) (c : List ((ℕ × ℤ) × (ℕ × ℤ))) :
    ∀ g ∈ (runtime T c).gates, g ∈ cs.gates :=
  fun _ hg => List.mem_of_mem_drop hg

theorem runtime_reads_rowLocal (T : Set (List Fp)) (c : List ((ℕ × ℤ) × (ℕ × ℤ))) :
    ∀ e ∈ (runtime T c).gates ++ (runtime T c).inputs, e.rowLocal readFixed readSel = true :=
  fun e he => List.all_eq_true.1 runtime_rowLocal e he

theorem runtimeLookup_inputs (T : Set (List Fp)) (c : List ((ℕ × ℤ) × (ℕ × ℤ))) :
    runtimeLookup.inputs = (runtime T c).inputs :=
  (runtime_inputs T c).symm

theorem runtimeLookup_table (I : Index Fp) (inst : ℕ → Fp[X]) (hidden : Fin 24 → Fp[X])
    (advice : ℕ → Fp[X]) (i : ℕ) :
    rowTuple I inst hidden advice runtimeLookup.table i = [(I.fixed 0).eval (I.omega ^ i),
      (I.fixed 1).eval (I.omega ^ i), (I.fixed 2).eval (I.omega ^ i)] := by
  show rowTuple I inst hidden advice [.fixed 0 0, .fixed 1 0, .fixed 2 0] i = _
  simp [rowTuple, rowEnv, round1Polys, Polys.env, Expr.eval]

/-- **Zuring's runtime is placed in the measured system and its key**, given four facts about the
key that the export doesn't carry: its copy permutation `σ` joins every copy the runtime's region
makes (`hσ`); its switch columns are the layout's (`hkey`); the rows of Orchard's Sinsemilla
table columns are in the table (`htab`); and its usable rows hold the runtime's region (`hrows`,
which key generation checks). Everything else is decided. -/
theorem halo2Runtime (S : ℕ → Fp × Fp) (hS : S 0 = (s0x, s0y)) (I : Index Fp)
    (inst : ℕ → Fp[X]) (σ : Equiv.Perm (PermCell cs (usableRows cs I)))
    (hσ : ∀ s ∈ runtimeCopies, Joins cs σ s.1.1 s.1.2 s.2.1 s.2.2)
    (hkey : KeyLayout I layout readFixed readSel)
    (htab : ∀ i < usableRows cs I, [(I.fixed 0).eval (I.omega ^ i), (I.fixed 1).eval (I.omega ^ i),
      (I.fixed 2).eval (I.omega ^ i)] ∈ DeltaLean.Zuring.sinsemillaTable S)
    (hrows : runtimeRows.2 ≤ usableRows cs I) (hR : I.Rows (usableRows cs I)) :
    Halo2Runtime cs (runtime (DeltaLean.Zuring.sinsemillaTable S) slotCopies) layout wiring I inst
      σ where
  wf := runtime_wf _
  placed := placed _
  base := ⟨_, runtime_base _ _, DeltaLean.Zuring.base_mem s0x s0y S hS⟩
  reads := ⟨readFixed, readSel, runtime_reads_rowLocal _ _, hkey⟩
  gates := runtime_gates_mem _ _
  lookup := ⟨runtimeLookup, runtimeLookup_mem, runtimeLookup_inputs _ _,
    fun hidden advice i hi => by
      rw [runtimeLookup_table]
      exact htab i hi⟩
  window := layout_window I hrows
  usable := hR.usable_lt
  copies := runtime_copies_joins _ I σ hσ
  ports := by
    rw [runtime_portCol]
    exact wiring_joins I σ hσ

/-- **halo2's relation for the measured system gives Orchard's and the program's.** A witness in
the measured system's relation, with a program confined to the runtime's rows, satisfies stock
Orchard's constraints (`conservative`), and the program accepts its port values: the runtime's
soundness (`Halo2Runtime.sound`), read through `Halo2Runtime.runsWith`. -/
theorem halo2Rel_runtime (S : ℕ → Fp × Fp) (hS : S 0 = (s0x, s0y)) (I : Index Fp)
    (inst : ℕ → Fp[X]) (σA : Equiv.Perm (PermCell orchard (usableRows orchard I)))
    (σB : Equiv.Perm (PermCell cs (usableRows cs I)))
    (hσA : ∀ x y, σA.SameCycle x y → σB.SameCycle (cellMap I x) (cellMap I y))
    (hσ : ∀ s ∈ runtimeCopies, Joins cs σB s.1.1 s.1.2 s.2.1 s.2.2)
    (hkey : KeyLayout I layout readFixed readSel)
    (htab : ∀ i < usableRows cs I, [(I.fixed 0).eval (I.omega ^ i), (I.fixed 1).eval (I.omega ^ i),
      (I.fixed 2).eval (I.omega ^ i)] ∈ DeltaLean.Zuring.sinsemillaTable S)
    (hrows : runtimeRows.2 ≤ usableRows cs I) (hR : I.Rows (usableRows cs I))
    (hidden : Fin 24 → Fp[X]) (advice : ℕ → Fp[X]) (h : Halo2Rel cs I inst σB hidden advice)
    (hconf : ∀ j i, i ∉ layout.active → hiddenRows I (usableRows cs I) hidden j i = 0) :
    (∀ φ, Halo2Rel orchard I inst σA φ advice) ∧
      (runtime (DeltaLean.Zuring.sinsemillaTable S) slotCopies).ProgAccepts layout wiring
        (hiddenRows I (usableRows cs I) hidden) (wiring.ports (rowsOf I advice)) := by
  have hrt := halo2Runtime S hS I inst σB hσ hkey htab hrows hR
  refine ⟨conservative I inst σA σB hσA hidden advice h, ?_⟩
  have hrun := hrt.runsWith (fun (_ : ℕ → Fp[X]) (_ : ℕ → ℤ → Fp) => True) (fun _ _ _ => trivial)
    hidden advice h
  exact (hrt.sound (fun (_ : ℕ → Fp[X]) (_ : ℕ → ℤ → Fp) => True)
    (hiddenRows I (usableRows cs I) hidden) hconf inst (rowsOf I advice) (rowsOf I advice) hrun).2

/-- **The measured system is knowledge-sound for Orchard and the program, with halo2's soundness
proved.** The fork's verifier for the measured key accepts, except on a `halo2Error cs I` fraction
of the challenges, only bounded provers whose advice satisfies stock Orchard's constraints, with
every program, and whose program, if confined to the runtime's rows, accepts the advice's port
values. The hypotheses are facts about the key: the copy refinement `hσA` (conservativity), the
copies `hσ`, the switch columns `hkey`, the table `htab` and the usable rows `hrows`; and halo2's
requirements on the key and the instance (`hD`, `hR`, `hC`, `hinst`). -/
theorem runtime_knowledgeSound (S : ℕ → Fp × Fp) (hS : S 0 = (s0x, s0y)) (I : Index Fp)
    (inst : ℕ → Fp[X]) (σA : Equiv.Perm (PermCell orchard (usableRows orchard I)))
    (σB : Equiv.Perm (PermCell cs (usableRows cs I)))
    (hσA : ∀ x y, σA.SameCycle x y → σB.SameCycle (cellMap I x) (cellMap I y))
    (hσ : ∀ s ∈ runtimeCopies, Joins cs σB s.1.1 s.1.2 s.2.1 s.2.2)
    (hkey : KeyLayout I layout readFixed readSel)
    (htab : ∀ i < usableRows cs I, [(I.fixed 0).eval (I.omega ^ i), (I.fixed 1).eval (I.omega ^ i),
      (I.fixed 2).eval (I.omega ^ i)] ∈ DeltaLean.Zuring.sinsemillaTable S)
    (hrows : runtimeRows.2 ≤ usableRows cs I) (hD : I.Degrees) (hR : I.Rows (usableRows cs I))
    (hC : I.Copies cs (usableRows cs I) σB) (hinst : ∀ c, (inst c).natDegree < I.n) :
    KnowledgeSound (acceptFork cs I inst)
      (fun P => (∀ j i, i ∉ layout.active → hiddenRows I (usableRows cs I) P.hidden j i = 0) →
        (∀ φ, Halo2Rel orchard I inst σA φ P.advice) ∧
          (runtime (DeltaLean.Zuring.sinsemillaTable S) slotCopies).ProgAccepts layout wiring
            (hiddenRows I (usableRows cs I) P.hidden) (wiring.ports (rowsOf I P.advice)))
      (fun P => P.Bounded I.n I.d) (halo2Error cs I) :=
  KnowledgeSound.mono (fun P _ hB hconf => halo2Rel_runtime S hS I inst σA σB hσA hσ hkey htab
    hrows hR P.hidden P.advice hB hconf) (fork_knowledgeSound I inst σB hD hR hC hinst)

end Export.Zuring

end DeltaLean
