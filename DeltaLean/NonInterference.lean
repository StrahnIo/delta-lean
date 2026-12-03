import DeltaLean.Linearization

/-!
# Non-interference (Corollary "Non-interference"), with the hypothesis it needs

The paper's corollary says: if the program is confined and `k_p` vanishes on every flex row that
holds port `p`, then whether a package is accepted is independent of the value on port `p`,
because a confined program reaches `A` only through ports. This file states that precisely at the
level of the constraint system, and proves it. **Confinement** (every program column vanishes
outside the runtime's rows) is the hypothesis an earlier version of the corollary left out; its
argument needs it. The runtime's lookup is switched on by hidden
columns (`QW`, `QR`), not by a public column, so without confinement a program can place a
lookup on the host's own rows and constrain the host's cells directly.
`DeltaLean/Runtime.lean` instantiates this file for the delta-runtime engine and for Zuring, and
proves that without confinement the corollary fails.

## The model

* A trace `T c i` gives every advice cell (column `c`, row `i`). A `Layout` gives the public
  fixed and selector values by row, the runtime's active rows `L.active` (where its gates can be
  switched on), and `L.cells`, the rows of the runtime's cells (the active rows and the row after
  each).
* A `Runtime` is a list of gate polynomials, each switched on by a public column (a factor
  `fixed q 0` or a selector), a lookup (input expressions and a table), and copy constraints
  among its own cells. Every gate and lookup applies on every row, as in halo2.
* The host's trace `h` and the runtime's cells `r` are merged by `merge`: rows in `L.cells` come
  from `r`, all others from `h`. Port `q` is the host cell `W.portCell q`, and the runtime's
  PORT cell on a flex row that holds `q` must equal it (the copy constraint of the port wiring).
* `Accepts φ h`: for program `φ` (the hidden columns, by row), some runtime cells satisfy the
  runtime's constraints next to host trace `h`. A proof verifies iff some host witness satisfies
  the host's constraints and `Accepts φ h`.

`nonInterference` shows that, with confinement and `k_p = 0` on `p`'s rows, `Accepts φ h` is a
function of the port values of `h`, and that function ignores port `p`. Its hypotheses about the
runtime are syntactic (`Runtime.wf`) and are checked by computation for the real constraint
systems.
-/

open Classical

noncomputable section

namespace DeltaLean

variable {F : Type*} [Field F] {m : ℕ}

/-- The public side of the layout. -/
structure Layout (F : Type*) where
  fixed : ℕ → ℤ → F
  selector : ℕ → ℤ → F
  active : Set ℤ
  cells : Set ℤ

/-- The environment of row `i`: a query at rotation `r` reads row `i + r`. -/
def envAt (L : Layout F) (T : ℕ → ℤ → F) (φ : Fin m → ℤ → F) (i : ℤ) : Env F m where
  selector s := L.selector s i
  fixed c r := L.fixed c (i + r)
  advice c r := T c (i + r)
  inst _ _ := 0
  hidden j r := φ j (i + r)
  known _ := 0
  permuted _ _ := 0
  product _ _ := 0

namespace Expr

/-- A product factor of `e` is the query `fixed q 0`. -/
def hasFixedFactor (q : ℕ) : Expr F m → Bool
  | .fixed c r => c == q && r == 0
  | .mul a b => a.hasFixedFactor q || b.hasFixedFactor q
  | .const _ | .selector _ | .advice _ _ | .inst _ _ | .hidden _ _ | .known _ | .permuted _ _
  | .product _ _ | .neg _ | .add _ _ | .scale _ _ => false

/-- A product factor of `e` is the selector `s`. -/
def hasSelFactor (s : ℕ) : Expr F m → Bool
  | .selector s' => s' == s
  | .mul a b => a.hasSelFactor s || b.hasSelFactor s
  | .const _ | .fixed _ _ | .advice _ _ | .inst _ _ | .hidden _ _ | .known _ | .permuted _ _
  | .product _ _ | .neg _ | .add _ _ | .scale _ _ => false

/-- `e` is the query `hidden j 0`. -/
def isHidden0 (j : Fin m) : Expr F m → Bool
  | .hidden j' r => j' == j && r == 0
  | _ => false

/-- Every advice query is at rotation 0 or 1. -/
def advRot01 : Expr F m → Bool
  | .advice _ r => r == 0 || r == 1
  | .neg a => a.advRot01
  | .add a b => a.advRot01 && b.advRot01
  | .mul a b => a.advRot01 && b.advRot01
  | .scale a _ => a.advRot01
  | .const _ | .selector _ | .fixed _ _ | .inst _ _ | .hidden _ _ | .known _ | .permuted _ _
  | .product _ _ => true

/-- Column `pc` is queried only at rotation 0. -/
def portRot0 (pc : ℕ) : Expr F m → Bool
  | .advice c r => c != pc || r == 0
  | .neg a => a.portRot0 pc
  | .add a b => a.portRot0 pc && b.portRot0 pc
  | .mul a b => a.portRot0 pc && b.portRot0 pc
  | .scale a _ => a.portRot0 pc
  | .const _ | .selector _ | .fixed _ _ | .inst _ _ | .hidden _ _ | .known _ | .permuted _ _
  | .product _ _ => true

/-- The port column `pc` is read only inside a product `k_p · t`, with `k_p` the hidden query
`hidden kp 0` and `t` reading `pc` only at the current row: the universal gate's `k_p · port`. -/
def portSafe (pc : ℕ) (kp : Fin m) : Expr F m → Bool
  | .advice c _ => c != pc
  | .neg a => a.portSafe pc kp
  | .add a b => a.portSafe pc kp && b.portSafe pc kp
  | .mul a b =>
      (a.portSafe pc kp && b.portSafe pc kp) || (a.isHidden0 kp && b.portRot0 pc) ||
        (b.isHidden0 kp && a.portRot0 pc)
  | .scale a _ => a.portSafe pc kp
  | .const _ | .selector _ | .fixed _ _ | .inst _ _ | .hidden _ _ | .known _ | .permuted _ _
  | .product _ _ => true

/-- The value of `e` when every hidden query is 0, if that value doesn't depend on any other
query. -/
def cwhz : Expr F m → Option F
  | .const c => some c
  | .hidden _ _ => some 0
  | .neg a => (cwhz a).map fun x => -x
  | .add a b =>
    match cwhz a, cwhz b with
    | some x, some y => some (x + y)
    | _, _ => none
  | .mul a b =>
    match cwhz a, cwhz b with
    | some x, some y => some (x * y)
    | some x, none => if x = 0 then some 0 else none
    | none, some y => if y = 0 then some 0 else none
    | none, none => none
  | .scale a s => (cwhz a).map fun x => x * s
  | .selector _ | .fixed _ _ | .advice _ _ | .inst _ _ | .known _ | .permuted _ _
  | .product _ _ => none

theorem eval_eq_zero_of_hasFixedFactor (ρ : Env F m) (q : ℕ) (hq : ρ.fixed q 0 = 0) :
    ∀ e : Expr F m, e.hasFixedFactor q = true → e.eval ρ = 0 := by
  intro e
  induction e with
  | fixed c r =>
    intro h
    simp only [hasFixedFactor, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hq
  | mul a b iha ihb =>
    intro h
    simp only [hasFixedFactor, Bool.or_eq_true] at h
    simp only [eval]
    rcases h with h | h
    · rw [iha h, zero_mul]
    · rw [ihb h, mul_zero]
  | _ => intro h; simp [hasFixedFactor] at h

theorem eval_eq_zero_of_hasSelFactor (ρ : Env F m) (s : ℕ) (hs : ρ.selector s = 0) :
    ∀ e : Expr F m, e.hasSelFactor s = true → e.eval ρ = 0 := by
  intro e
  induction e with
  | selector s' =>
    intro h
    simp only [hasSelFactor, beq_iff_eq] at h
    subst h
    exact hs
  | mul a b iha ihb =>
    intro h
    simp only [hasSelFactor, Bool.or_eq_true] at h
    simp only [eval]
    rcases h with h | h
    · rw [iha h, zero_mul]
    · rw [ihb h, mul_zero]
  | _ => intro h; simp [hasSelFactor] at h

omit [Field F] in
theorem eq_of_isHidden0 {j : Fin m} {e : Expr F m} (h : e.isHidden0 j = true) :
    e = .hidden j 0 := by
  cases e with
  | hidden j' r =>
    simp only [isHidden0, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]
  | _ => simp [isHidden0] at h

/-- An expression reading advice only at rotations 0 and 1 is the same on two traces that agree on
rows `i` and `i + 1`. -/
theorem eval_congr_rows (L : Layout F) (φ : Fin m → ℤ → F) (i : ℤ) (T T' : ℕ → ℤ → F)
    (hT : ∀ c, T c i = T' c i ∧ T c (i + 1) = T' c (i + 1)) :
    ∀ e : Expr F m, e.advRot01 = true → e.eval (envAt L T φ i) = e.eval (envAt L T' φ i) := by
  intro e
  induction e with
  | advice c r =>
    intro h
    simp only [advRot01, Bool.or_eq_true, beq_iff_eq] at h
    simp only [eval, envAt]
    rcases h with rfl | rfl
    · rw [add_zero]; exact (hT c).1
    · exact (hT c).2
  | neg a ih => intro h; simp only [advRot01] at h; simp only [eval, ih h]
  | add a b iha ihb =>
    intro h
    simp only [advRot01, Bool.and_eq_true] at h
    simp only [eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    intro h
    simp only [advRot01, Bool.and_eq_true] at h
    simp only [eval, iha h.1, ihb h.2]
  | scale a s ih => intro h; simp only [advRot01] at h; simp only [eval, ih h]
  | _ => intro _; rfl

/-- An expression reading column `pc` only at rotation 0 is the same on two traces that differ
only in `pc` on rows of `Pset`, at a row outside `Pset`. -/
theorem eval_congr_portRot0 (L : Layout F) (φ : Fin m → ℤ → F) (pc : ℕ) (Pset : Set ℤ)
    (T T' : ℕ → ℤ → F) (hT : ∀ c j, ¬ (c = pc ∧ j ∈ Pset) → T c j = T' c j) (i : ℤ)
    (hi : i ∉ Pset) :
    ∀ e : Expr F m, e.portRot0 pc = true → e.eval (envAt L T φ i) = e.eval (envAt L T' φ i) := by
  intro e
  induction e with
  | advice c r =>
    intro h
    simp only [portRot0, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    simp only [eval, envAt]
    apply hT
    rintro ⟨hc, hmem⟩
    rcases h with h | rfl
    · exact h hc
    · rw [add_zero] at hmem; exact hi hmem
  | neg a ih => intro h; simp only [portRot0] at h; simp only [eval, ih h]
  | add a b iha ihb =>
    intro h
    simp only [portRot0, Bool.and_eq_true] at h
    simp only [eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    intro h
    simp only [portRot0, Bool.and_eq_true] at h
    simp only [eval, iha h.1, ihb h.2]
  | scale a s ih => intro h; simp only [portRot0] at h; simp only [eval, ih h]
  | _ => intro _; rfl

/-- **The port lemma.** An expression that reads the port column only through `k_p · port` is the
same on two traces that differ only in the port column on rows of `Pset`, at a row where either
`k_p = 0` or the row is outside `Pset`. -/
theorem eval_congr_portSafe (L : Layout F) (φ : Fin m → ℤ → F) (pc : ℕ) (kp : Fin m)
    (Pset : Set ℤ) (T T' : ℕ → ℤ → F) (hT : ∀ c j, ¬ (c = pc ∧ j ∈ Pset) → T c j = T' c j)
    (i : ℤ) (hkp : i ∈ Pset → φ kp i = 0) :
    ∀ e : Expr F m, e.portSafe pc kp = true →
      e.eval (envAt L T φ i) = e.eval (envAt L T' φ i) := by
  intro e
  induction e with
  | advice c r =>
    intro h
    simp only [portSafe, bne_iff_ne, ne_eq] at h
    simp only [eval, envAt]
    exact hT c (i + r) fun hc => h hc.1
  | mul a b iha ihb =>
    intro h
    simp only [portSafe, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨hb, ha⟩
    · simp only [eval, iha ha, ihb hb]
    · rw [eq_of_isHidden0 ha]
      by_cases hi : i ∈ Pset
      · simp only [eval, envAt, add_zero, hkp hi, zero_mul]
      · simp only [eval]
        rw [eval_congr_portRot0 L φ pc Pset T T' hT i hi b hb]
        rfl
    · rw [eq_of_isHidden0 hb]
      by_cases hi : i ∈ Pset
      · simp only [eval, envAt, add_zero, hkp hi, mul_zero]
      · simp only [eval]
        rw [eval_congr_portRot0 L φ pc Pset T T' hT i hi a ha]
        rfl
  | neg a ih => intro h; simp only [portSafe] at h; simp only [eval, ih h]
  | add a b iha ihb =>
    intro h
    simp only [portSafe, Bool.and_eq_true] at h
    simp only [eval, iha h.1, ihb h.2]
  | scale a s ih => intro h; simp only [portSafe] at h; simp only [eval, ih h]
  | _ => intro _; rfl

/-- An expression whose value is `c` once every hidden query is 0 has value `c` where the
program vanishes (hidden queries at rotation 0, by (K2)). -/
theorem eval_of_cwhz (ρ : Env F m) (hz : ∀ j, ρ.hidden j 0 = 0) :
    ∀ (e : Expr F m) (c : F), e.cwhz = some c → e.rot0 = true → e.eval ρ = c := by
  intro e
  induction e with
  | const c' =>
    intro c h _
    simp only [cwhz, Option.some.injEq] at h
    simp only [eval, h]
  | hidden j r =>
    intro c h hr
    simp only [cwhz, Option.some.injEq] at h
    simp only [rot0, decide_eq_true_eq] at hr
    subst hr
    subst h
    exact hz j
  | neg a ih =>
    intro c h hr
    simp only [rot0] at hr
    cases ha : a.cwhz with
    | none => simp [cwhz, ha] at h
    | some x =>
      simp only [cwhz, ha, Option.map, Option.some.injEq] at h
      simp only [eval, ih x ha hr, h]
  | add a b iha ihb =>
    intro c h hr
    simp only [rot0, Bool.and_eq_true] at hr
    cases ha : a.cwhz with
    | none => simp [cwhz, ha] at h
    | some x =>
      cases hb : b.cwhz with
      | none => simp [cwhz, ha, hb] at h
      | some y =>
        simp only [cwhz, ha, hb, Option.some.injEq] at h
        simp only [eval, iha x ha hr.1, ihb y hb hr.2, h]
  | mul a b iha ihb =>
    intro c h hr
    simp only [rot0, Bool.and_eq_true] at hr
    cases ha : a.cwhz with
    | none =>
      cases hb : b.cwhz with
      | none => simp [cwhz, ha, hb] at h
      | some y =>
        simp only [cwhz, ha, hb] at h
        split_ifs at h with hy
        simp only [Option.some.injEq] at h
        simp only [eval, ihb y hb hr.2, hy, mul_zero, ← h]
    | some x =>
      cases hb : b.cwhz with
      | none =>
        simp only [cwhz, ha, hb] at h
        split_ifs at h with hx
        simp only [Option.some.injEq] at h
        simp only [eval, iha x ha hr.1, hx, zero_mul, ← h]
      | some y =>
        simp only [cwhz, ha, hb, Option.some.injEq] at h
        simp only [eval, iha x ha hr.1, ihb y hb hr.2, h]
  | scale a s ih =>
    intro c h hr
    simp only [rot0] at hr
    cases ha : a.cwhz with
    | none => simp [cwhz, ha] at h
    | some x =>
      simp only [cwhz, ha, Option.map, Option.some.injEq] at h
      simp only [eval, ih x ha hr, h]
  | _ => intro c h _; simp [cwhz] at h

theorem map_eval_of_cwhz (ρ : Env F m) (hz : ∀ j, ρ.hidden j 0 = 0) :
    ∀ (l : List (Expr F m)) (t0 : List F), l.map cwhz = t0.map some →
      (∀ e ∈ l, e.rot0 = true) → l.map (eval ρ) = t0
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | e :: l, c :: t0, h, hr => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨eval_of_cwhz ρ hz e c h.1 (hr e (by simp)),
      map_eval_of_cwhz ρ hz l t0 h.2 fun e' he' => hr e' (by simp [he'])⟩

end Expr

/-- A public column that switches a gate on. -/
inductive Switch
  | fixed (q : ℕ)
  | selector (s : ℕ)

namespace Switch

/-- The gate has this switch as a product factor. -/
def test (sw : Switch) (e : Expr F m) : Bool :=
  match sw with
  | .fixed q => e.hasFixedFactor q
  | .selector s => e.hasSelFactor s

/-- The switch's public value on row `i`. -/
def value (L : Layout F) : Switch → ℤ → F
  | .fixed q, i => L.fixed q i
  | .selector s, i => L.selector s i

theorem eval_eq_zero (L : Layout F) (T : ℕ → ℤ → F) (φ : Fin m → ℤ → F) (i : ℤ) (sw : Switch)
    (e : Expr F m) (he : sw.test e = true) (h0 : sw.value L i = 0) :
    e.eval (envAt L T φ i) = 0 := by
  cases sw with
  | fixed q =>
    refine Expr.eval_eq_zero_of_hasFixedFactor _ q ?_ e he
    simpa [envAt, value] using h0
  | selector s =>
    refine Expr.eval_eq_zero_of_hasSelFactor _ s ?_ e he
    simpa [envAt, value] using h0

end Switch

/-- The runtime's constraint system: gates, their switches, one lookup, copies among its own
cells, the PORT column and the hidden column `k_p`. -/
structure Runtime (F : Type*) (m : ℕ) where
  gates : List (Expr F m)
  switches : List Switch
  inputs : List (Expr F m)
  table : Set (List F)
  copies : List ((ℕ × ℤ) × (ℕ × ℤ))
  portCol : ℕ
  kp : Fin m

/-- Where the ports are: flex row `i` holds port `portAt i`, and port `q` is the host cell
`portCell q`. -/
structure Wiring (P : ℕ) where
  portAt : ℤ → Option (Fin P)
  portCell : Fin P → ℕ × ℤ

/-- The port values of a host trace. -/
def Wiring.ports {P : ℕ} (W : Wiring P) (h : ℕ → ℤ → F) : Fin P → F :=
  fun q => h (W.portCell q).1 (W.portCell q).2

/-- Host cells outside `L.cells`, the runtime's cells inside. -/
def merge (L : Layout F) (h r : ℕ → ℤ → F) : ℕ → ℤ → F :=
  fun c i => if i ∈ L.cells then r c i else h c i

namespace Runtime

/-- The syntactic conditions, checked by computation. Every gate is switched on by one of the
switches, reads advice only at rotations 0 and 1, and reads the PORT column only as
`k_p · port`. The lookup's inputs read advice at rotations 0 and 1, never the PORT column, and
query hidden columns only at rotation 0. No copy constraint touches the PORT column. -/
def wf (rt : Runtime F m) : Bool :=
  rt.gates.all (fun g => rt.switches.any (fun s => s.test g) && g.advRot01 &&
      g.portSafe rt.portCol rt.kp) &&
    rt.inputs.all (fun e => e.advRot01 && e.portSafe rt.portCol rt.kp && e.rot0) &&
    rt.copies.all fun cc => cc.1.1 != rt.portCol && cc.2.1 != rt.portCol

/-- The runtime's constraints hold on trace `T` for program `φ`. -/
def Sat (rt : Runtime F m) (L : Layout F) (T : ℕ → ℤ → F) (φ : Fin m → ℤ → F) : Prop :=
  (∀ i, ∀ g ∈ rt.gates, g.eval (envAt L T φ i) = 0) ∧
    (∀ i, rt.inputs.map (fun e => e.eval (envAt L T φ i)) ∈ rt.table) ∧
    ∀ cc ∈ rt.copies, T cc.1.1 cc.1.2 = T cc.2.1 cc.2.2

/-- The layout facts: every switch is 0 outside the active rows, an active row and the row after
it are runtime cells, and so are the cells of the copy constraints. -/
structure Placed (rt : Runtime F m) (L : Layout F) : Prop where
  switch_off : ∀ sw ∈ rt.switches, ∀ i, i ∉ L.active → sw.value L i = 0
  active_cells : ∀ i ∈ L.active, i ∈ L.cells ∧ i + 1 ∈ L.cells
  copy_cells : ∀ cc ∈ rt.copies, cc.1.2 ∈ L.cells ∧ cc.2.2 ∈ L.cells

/-- Program `φ` is accepted next to host trace `h`: some runtime cells satisfy the runtime's
constraints, and every PORT cell holds its port's value. -/
def Accepts {P : ℕ} (rt : Runtime F m) (L : Layout F) (W : Wiring P) (φ : Fin m → ℤ → F)
    (h : ℕ → ℤ → F) : Prop :=
  ∃ r : ℕ → ℤ → F, rt.Sat L (merge L h r) φ ∧
    ∀ i q, W.portAt i = some q → r rt.portCol i = W.ports h q

/-- With confinement, the runtime's constraints don't read the host: traces that agree on the
runtime's cells satisfy them alike. -/
theorem sat_of_cells (rt : Runtime F m) (L : Layout F) (hwf : rt.wf = true) (hpl : rt.Placed L)
    (t0 : List F) (ht0 : rt.inputs.map Expr.cwhz = t0.map some) (ht0T : t0 ∈ rt.table)
    (φ : Fin m → ℤ → F) (hconf : ∀ j i, i ∉ L.active → φ j i = 0)
    (T T' : ℕ → ℤ → F) (hTT : ∀ c i, i ∈ L.cells → T c i = T' c i) :
    rt.Sat L T φ → rt.Sat L T' φ := by
  simp only [wf, Bool.and_eq_true, List.all_eq_true] at hwf
  obtain ⟨⟨hg, hin⟩, -⟩ := hwf
  rintro ⟨hgates, hlook, hcopies⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i g hgm
    have hgf := hg g hgm
    simp only [List.any_eq_true] at hgf
    obtain ⟨⟨⟨sw, hsw, hst⟩, hrot⟩, -⟩ := hgf
    by_cases hi : i ∈ L.active
    · have hrows := hpl.active_cells i hi
      rw [← Expr.eval_congr_rows L φ i T T'
        (fun c => ⟨hTT c i hrows.1, hTT c (i + 1) hrows.2⟩) g hrot]
      exact hgates i g hgm
    · exact Switch.eval_eq_zero L T' φ i sw g hst (hpl.switch_off sw hsw i hi)
  · intro i
    by_cases hi : i ∈ L.active
    · have hrows := hpl.active_cells i hi
      have heq : rt.inputs.map (fun e => e.eval (envAt L T' φ i)) =
          rt.inputs.map (fun e => e.eval (envAt L T φ i)) := by
        apply List.map_congr_left
        intro e he
        exact (Expr.eval_congr_rows L φ i T T'
          (fun c => ⟨hTT c i hrows.1, hTT c (i + 1) hrows.2⟩) e (hin e he).1.1).symm
      rw [heq]
      exact hlook i
    · have hz : ∀ j, (envAt L T' φ i).hidden j 0 = 0 := fun j => by
        simp [envAt, hconf j i hi]
      have hmap := Expr.map_eval_of_cwhz (envAt L T' φ i) hz rt.inputs t0 ht0 fun e he =>
        (hin e he).2
      rw [show (rt.inputs.map fun e => e.eval (envAt L T' φ i)) =
          rt.inputs.map (Expr.eval (envAt L T' φ i)) from rfl, hmap]
      exact ht0T
  · intro cc hcc
    rw [← hTT _ _ (hpl.copy_cells cc hcc).1, ← hTT _ _ (hpl.copy_cells cc hcc).2]
    exact hcopies cc hcc

/-- A program with `k_p = 0` on the rows of `Pset` doesn't see the PORT cells there. -/
theorem sat_of_port (rt : Runtime F m) (L : Layout F) (hwf : rt.wf = true)
    (φ : Fin m → ℤ → F) (Pset : Set ℤ) (hkp : ∀ i ∈ Pset, φ rt.kp i = 0)
    (T T' : ℕ → ℤ → F) (hT : ∀ c j, ¬ (c = rt.portCol ∧ j ∈ Pset) → T c j = T' c j) :
    rt.Sat L T φ → rt.Sat L T' φ := by
  simp only [wf, Bool.and_eq_true, List.all_eq_true] at hwf
  obtain ⟨⟨hg, hin⟩, hcp⟩ := hwf
  rintro ⟨hgates, hlook, hcopies⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i g hgm
    rw [← Expr.eval_congr_portSafe L φ rt.portCol rt.kp Pset T T' hT i (hkp i) g (hg g hgm).2]
    exact hgates i g hgm
  · intro i
    have heq : rt.inputs.map (fun e => e.eval (envAt L T' φ i)) =
        rt.inputs.map (fun e => e.eval (envAt L T φ i)) := by
      apply List.map_congr_left
      intro e he
      exact (Expr.eval_congr_portSafe L φ rt.portCol rt.kp Pset T T' hT i (hkp i) e
        (hin e he).1.2).symm
    rw [heq]
    exact hlook i
  · intro cc hcc
    have hc := hcp cc hcc
    simp only [bne_iff_ne, ne_eq] at hc
    rw [← hT _ _ fun h => hc.1 h.1, ← hT _ _ fun h => hc.2 h.1]
    exact hcopies cc hcc

end Runtime

/-- **Corollary (Non-interference), with confinement.** Let the runtime pass its syntactic checks
and sit in the layout as `Placed` says, and let its lookup accept the all-zero program's input
`t0`. If program `φ` is confined (every program column vanishes outside the active rows) and
`k_p` vanishes on every row that holds port `p`, then acceptance is a function of the host's
port values, and that function doesn't depend on port `p`. -/
theorem nonInterference (rt : Runtime F m) (L : Layout F) {P : ℕ} (W : Wiring P)
    (hwf : rt.wf = true) (hpl : rt.Placed L)
    (t0 : List F) (ht0 : rt.inputs.map Expr.cwhz = t0.map some) (ht0T : t0 ∈ rt.table)
    (φ : Fin m → ℤ → F) (hconf : ∀ j i, i ∉ L.active → φ j i = 0)
    (p : Fin P) (hkp : ∀ i, W.portAt i = some p → φ rt.kp i = 0) :
    ∃ Pred : (Fin P → F) → Prop,
      (∀ h, rt.Accepts L W φ h ↔ Pred (W.ports h)) ∧
        ∀ v v' : Fin P → F, (∀ q, q ≠ p → v q = v' q) → (Pred v ↔ Pred v') := by
  have hsat : ∀ h r, rt.Sat L (merge L h r) φ ↔ rt.Sat L (merge L 0 r) φ := by
    intro h r
    have hc : ∀ (h1 h2 : ℕ → ℤ → F) c i, i ∈ L.cells → merge L h1 r c i = merge L h2 r c i :=
      fun h1 h2 c i hi => by simp [merge, hi]
    exact ⟨rt.sat_of_cells L hwf hpl t0 ht0 ht0T φ hconf _ _ (hc h 0),
      rt.sat_of_cells L hwf hpl t0 ht0 ht0T φ hconf _ _ (hc 0 h)⟩
  have hstep : ∀ v v' : Fin P → F, (∀ q, q ≠ p → v q = v' q) →
      (∃ r : ℕ → ℤ → F, rt.Sat L (merge L 0 r) φ ∧
        ∀ i q, W.portAt i = some q → r rt.portCol i = v q) →
      ∃ r : ℕ → ℤ → F, rt.Sat L (merge L 0 r) φ ∧
        ∀ i q, W.portAt i = some q → r rt.portCol i = v' q := by
    rintro v v' hvv ⟨r, hs, hp⟩
    refine ⟨fun c j => if c = rt.portCol ∧ W.portAt j = some p then v' p else r c j, ?_, ?_⟩
    · refine rt.sat_of_port L hwf φ {j | W.portAt j = some p} (fun i hi => hkp i hi) _ _ ?_ hs
      intro c j hcj
      have hcj' : ¬ (c = rt.portCol ∧ W.portAt j = some p) := hcj
      simp only [merge]
      rw [if_neg hcj']
    · intro i q hq
      by_cases hqp : q = p
      · subst hqp
        simp [hq]
      · show (if rt.portCol = rt.portCol ∧ W.portAt i = some p then v' p else r rt.portCol i) =
          v' q
        rw [if_neg fun h => hqp (Option.some.inj (hq.symm.trans h.2)), hp i q hq]
        exact hvv q hqp
  refine ⟨fun v => ∃ r : ℕ → ℤ → F, rt.Sat L (merge L 0 r) φ ∧
      ∀ i q, W.portAt i = some q → r rt.portCol i = v q, ?_, ?_⟩
  · intro h
    constructor
    · rintro ⟨r, hs, hp⟩
      exact ⟨r, (hsat h r).1 hs, hp⟩
    · rintro ⟨r, hs, hp⟩
      exact ⟨r, (hsat h r).2 hs, hp⟩
  · intro v v' hvv
    exact ⟨hstep v v' hvv, hstep v' v fun q hq => (hvv q hq).symm⟩

end DeltaLean
