import DeltaLean.Halo2.Lookup
import Zcash.Snark.Soundness.Argument.Permutation

/-!
# halo2's permutation argument

Given the vanishing argument's conclusion for the permutation's constraints, this file proves the
copy constraints: cells in the same cycle of the cell permutation `σ` hold equal values, except for
few `β, γ`. A cell is a permutation column (the sets' columns in order, `σ_col = known (4 + col)`)
and a usable row.

* `perm_rows`: the constraints on the rows. The first set's product is 1 on row 0, the last
  set's is 0 or 1 on row `u`, each set starts where the one before ended, and on every usable
  row each set's product advances by the ratio of its `σ` factors `v + β σ_col + γ` to its
  identity factors `v + β δ^col X + γ`.
* `perm_product`: telescoping across rows and sets (Ironwood's
  `chunkedGrandProduct_eq_or_cell_eq_zero`) gives the product of the `σ` factors over all cells
  equal to that of the identity factors, or a vanishing identity factor.
* `card_pair_map_eq_le`: Schwartz–Zippel for pairs. If the multisets of pairs `(v, a)` differ,
  at most `N` values of `β` merge their multisets of `v + β a`. Proved over any field through
  `∏ (Y + v + a X)` in `F[X][Y]`. Ironwood's `multiset_pair_eq_of_prod_eval_eq` is stated over
  `Fp` and asks `β` to avoid the roots of every coefficient.
* Ironwood's `perm_copy_constraints` turns the multiset of `(value, name)` pairs into the copy
  constraints, given distinct names (`Index.Copies.name_inj`).
* `card_vanish_not_copies`, `copies_sound`, `copies_knowledge`: at most `3 N` bad `β, γ` per
  `θ` and later challenge, `N` the number of cells.
-/

open Finset Polynomial

noncomputable section

namespace DeltaLean

variable {F : Type*} [Field F] {m : ℕ}

/-! ## Cells and the copy constraints -/

/-- Column `col` of the permutation: the sets' columns, in order. Its `σ` polynomial is
`known (4 + col)`. -/
def permCol (cs : CS F m) (col : ℕ) : Col m := cs.perm.flatten.getD col (.advice 0)

/-- The round-1 value of the permutation's column `col` on row `j`. -/
def permVal (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (hidden : Fin m → F[X])
    (advice : ℕ → F[X]) (col j : ℕ) : F :=
  (Col.query (F := F) (permCol cs col)).eval (rowEnv I inst hidden advice j)

/-- A cell of the permutation: one of its columns and a usable row. -/
abbrev PermCell (cs : CS F m) (u : ℕ) := Fin cs.perm.flatten.length × Fin u

/-- halo2's name of a cell, `δ^col ω^row`. -/
def cellName (cs : CS F m) (I : Index F) (u : ℕ) (x : PermCell cs u) : F :=
  cs.delta ^ (x.1 : ℕ) * I.omega ^ (x.2 : ℕ)

/-- **halo2's relation, copy part**: cells in the same cycle of `σ` hold equal values. -/
def CopiesHold (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (u : ℕ)
    (σ : Equiv.Perm (PermCell cs u)) (hidden : Fin m → F[X]) (advice : ℕ → F[X]) : Prop :=
  ∀ x y : PermCell cs u, σ.SameCycle x y →
    permVal cs I inst hidden advice x.1 x.2 = permVal cs I inst hidden advice y.1 y.2

/-- What the permutation argument needs of the verifying key, for the cell permutation `σ` that
the copy constraints encode: the rotation `lastRot` reaches row `u`, `known 3` is `X` on the
usable rows, `σ_col` takes each cell to the name of the cell `σ` sends it to, and the names are
distinct (halo2's δ-coset condition). -/
structure Index.Copies (I : Index F) (cs : CS F m) (u : ℕ) (σ : Equiv.Perm (PermCell cs u)) :
    Prop where
  lastRot : I.omega ^ cs.lastRot = I.omega ^ u
  xId : ∀ j < u, (I.known 3).eval (I.omega ^ j) = I.omega ^ j
  sigma : ∀ x : PermCell cs u,
    (I.known (4 + (x.1 : ℕ))).eval (I.omega ^ (x.2 : ℕ)) = cellName cs I u (σ x)
  name_inj : Function.Injective (cellName cs I u)

/-! ## The sets' columns among the permutation's columns -/

theorem getD_flatten_offset {α : Type*} (d : α) : ∀ (sets : List (List α)) (c i : ℕ),
    c < sets.length → i < (sets.getD c []).length →
      sets.flatten.getD (((sets.take c).map List.length).sum + i) d = (sets.getD c []).getD i d
  | [], _, _, hc, _ => absurd hc (by simp)
  | l :: ls, 0, i, _, hi => by
    simp only [List.getD_cons_zero] at hi
    simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.getD_cons_zero,
      List.flatten_cons]
    exact List.getD_append _ _ _ _ hi
  | l :: ls, c + 1, i, hc, hi => by
    simp only [List.getD_cons_succ] at hi
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ,
      List.flatten_cons]
    rw [add_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
    exact getD_flatten_offset d ls c i (by simpa using hc) hi

theorem offset_lt_length {α : Type*} : ∀ (sets : List (List α)) (c i : ℕ),
    c < sets.length → i < (sets.getD c []).length →
      ((sets.take c).map List.length).sum + i < sets.flatten.length
  | [], _, _, hc, _ => absurd hc (by simp)
  | l :: ls, 0, i, _, hi => by
    simp only [List.getD_cons_zero] at hi
    simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.flatten_cons,
      List.length_append]
    omega
  | l :: ls, c + 1, i, hc, hi => by
    simp only [List.getD_cons_succ] at hi
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
      List.length_append]
    have := offset_lt_length ls c i (by simpa using hc) hi
    omega

theorem prod_flatten_offsets {M : Type*} [CommMonoid M] {α : Type*} (g : ℕ → M) :
    ∀ sets : List (List α),
      ∏ c ∈ range sets.length, ∏ i ∈ range (sets.getD c []).length,
          g (((sets.take c).map List.length).sum + i) =
        ∏ col ∈ range sets.flatten.length, g col
  | [] => by simp
  | l :: ls => by
    have ih := prod_flatten_offsets (fun col => g (l.length + col)) ls
    rw [List.length_cons, prod_range_succ', List.flatten_cons, List.length_append, prod_range_add,
      ← ih]
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ,
      List.getD_cons_zero, List.take_zero, List.map_nil, List.sum_nil, zero_add, add_assoc]
    exact mul_comm _ _

/-! ## The permutation's constraints on the rows -/

/-- Set `c`'s grand product at row `j`. -/
def pZ (I : Index F) (P : Prover F m) (c : ℕ) (θ β γ : F) (j : ℕ) : F :=
  (P.products θ β γ (2 * c)).eval (I.omega ^ j)

/-- The first column of set `c`. -/
def permOff (cs : CS F m) (c : ℕ) : ℕ := ((cs.perm.take c).map List.length).sum

/-- The number of columns of set `c`. -/
def permWidth (cs : CS F m) (c : ℕ) : ℕ := (cs.perm.getD c []).length

/-- The `σ` factor of column `col` on row `j`, `v + σ_col(ω^j) β + γ`. -/
def sigFac (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (β γ : F)
    (col j : ℕ) : F :=
  permVal cs I inst P.hidden P.advice col j + (I.known (4 + col)).eval (I.omega ^ j) * β + γ

/-- The identity factor of column `col` on row `j`, `v + ω^j β δ^col + γ`. -/
def idFac (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (β γ : F)
    (col j : ℕ) : F :=
  permVal cs I inst P.hidden P.advice col j + I.omega ^ j * (β * cs.delta ^ col) + γ

omit [Field F] in
theorem round1_query (c : Col m) : (Col.query (F := F) c).round1 = true := by
  cases c <;> rfl

theorem eval_permLeft (β γ : F) (ρ : Env F m) : ∀ (o : ℕ) (cols : List (Col m)) (acc : Expr F m),
    (permLeft β γ o cols acc).eval ρ = acc.eval ρ * ∏ i ∈ range cols.length,
      ((Col.query (F := F) (cols.getD i (.advice 0))).eval ρ + ρ.known (4 + (o + i)) * β + γ)
  | _, [], acc => by simp [permLeft]
  | o, c :: cs, acc => by
    have hidx : ∀ i, o + 1 + i = o + (i + 1) := fun i => by omega
    simp only [permLeft]
    rw [eval_permLeft β γ ρ (o + 1) cs, List.length_cons, prod_range_succ']
    simp only [Expr.eval, Expr.sigma, List.getD_cons_succ, List.getD_cons_zero, add_zero, hidx]
    ring

theorem eval_permRight (β γ δ : F) (ρ : Env F m) :
    ∀ (o : ℕ) (cols : List (Col m)) (acc : Expr F m),
      (permRight β γ δ o cols acc).eval ρ = acc.eval ρ * ∏ i ∈ range cols.length,
        ((Col.query (F := F) (cols.getD i (.advice 0))).eval ρ + ρ.known 3 * (β * δ ^ (o + i)) + γ)
  | _, [], acc => by simp [permRight]
  | o, c :: cs, acc => by
    have hidx : ∀ i, o + 1 + i = o + (i + 1) := fun i => by omega
    simp only [permRight]
    rw [eval_permRight β γ δ ρ (o + 1) cs, List.length_cons, prod_range_succ']
    simp only [Expr.eval, Expr.xId, List.getD_cons_succ, List.getD_cons_zero, add_zero, hidx]
    ring

theorem eval_permLeft_set (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m)
    (θ β γ : F) (c : ℕ) (hc : c < cs.perm.length) (j : ℕ) :
    (permLeft β γ (0 + ((cs.perm.take c).map List.length).sum) (cs.perm.getD c [])
        (Expr.product (2 * (0 + c)) 1)).eval
        ((proverPolys I inst P θ β γ).env I.omega (I.omega ^ j)) =
      pZ I P c θ β γ (j + 1) * ∏ i ∈ range (permWidth cs c),
        sigFac cs I inst P β γ (permOff cs c + i) j := by
  rw [eval_permLeft]
  congr 1
  · simp only [Expr.eval, Polys.env, proverPolys, pZ, zero_add, zpow_one, pow_succ]
  · refine prod_congr rfl fun i hi => ?_
    rw [← getD_flatten_offset (.advice 0) cs.perm c i hc (mem_range.1 hi),
      Expr.eval_round1 I inst P θ β γ _ _ _ (round1_query _)]
    simp only [sigFac, permVal, permCol, permOff, rowEnv, Polys.env, proverPolys, zero_add]

theorem eval_permRight_set (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m)
    (θ β γ : F) (c : ℕ) (hc : c < cs.perm.length) (j : ℕ)
    (hX : (I.known 3).eval (I.omega ^ j) = I.omega ^ j) :
    (permRight β γ cs.delta (0 + ((cs.perm.take c).map List.length).sum) (cs.perm.getD c [])
        (Expr.product (2 * (0 + c)) 0)).eval
        ((proverPolys I inst P θ β γ).env I.omega (I.omega ^ j)) =
      pZ I P c θ β γ j * ∏ i ∈ range (permWidth cs c),
        idFac cs I inst P β γ (permOff cs c + i) j := by
  rw [eval_permRight]
  congr 1
  · simp only [Expr.eval, Polys.env, proverPolys, pZ, zero_add, zpow_zero, mul_one]
  · refine prod_congr rfl fun i hi => ?_
    rw [← getD_flatten_offset (.advice 0) cs.perm c i hc (mem_range.1 hi),
      Expr.eval_round1 I inst P θ β γ _ _ _ (round1_query _)]
    simp only [idFac, permVal, permCol, permOff, rowEnv, Polys.env, proverPolys, zero_add, hX]

theorem mem_permSets (β γ δ : F) : ∀ (s o : ℕ) (sets : List (List (Col m))) (c : ℕ),
    c < sets.length →
      Expr.mul (Expr.sub (permLeft β γ (o + ((sets.take c).map List.length).sum) (sets.getD c [])
          (Expr.product (2 * (s + c)) 1))
        (permRight β γ δ (o + ((sets.take c).map List.length).sum) (sets.getD c [])
          (Expr.product (2 * (s + c)) 0))) Expr.active ∈ permSets β γ δ s o sets
  | _, _, [], _, hc => absurd hc (by simp)
  | s, o, cols :: rest, 0, _ => by simp [permSets]
  | s, o, cols :: rest, c + 1, hc => by
    simp only [permSets]
    refine List.mem_cons_of_mem _ ?_
    have h := mem_permSets β γ δ (s + 1) (o + cols.length) rest c (by simpa using hc)
    have e1 : o + (((cols :: rest).take (c + 1)).map List.length).sum =
        o + cols.length + ((rest.take c).map List.length).sum := by
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      omega
    have e2 : s + (c + 1) = s + 1 + c := by omega
    rw [e1, e2, List.getD_cons_succ]
    exact h

theorem mem_constraints_of_perm (cs : CS F m) (θ β γ : F) :
    ∀ g ∈ permConstraints cs β γ, g ∈ constraints cs θ β γ := by
  intro g hg
  rw [constraints]
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr hg)))

/-- What the permutation's constraints say on the rows. -/
structure PermRows (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (u : ℕ)
    (θ β γ : F) : Prop where
  z0 : 0 < cs.perm.length → pZ I P 0 θ β γ 0 = 1
  zend : 0 < cs.perm.length →
    pZ I P (cs.perm.length - 1) θ β γ u = 0 ∨ pZ I P (cs.perm.length - 1) θ β γ u = 1
  chain : ∀ c, c + 1 < cs.perm.length → pZ I P (c + 1) θ β γ 0 = pZ I P c θ β γ u
  step : ∀ c < cs.perm.length, ∀ j < u,
    pZ I P c θ β γ (j + 1) * ∏ i ∈ range (permWidth cs c), sigFac cs I inst P β γ (permOff cs c + i) j =
      pZ I P c θ β γ j * ∏ i ∈ range (permWidth cs c), idFac cs I inst P β γ (permOff cs c + i) j

/-- **The permutation's constraints, read on the rows.** -/
theorem perm_rows (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (u : ℕ)
    (hR : I.Rows u) (hlast : I.omega ^ cs.lastRot = I.omega ^ u)
    (hX : ∀ j < u, (I.known 3).eval (I.omega ^ j) = I.omega ^ j) (θ β γ : F)
    (hv : ConstraintsVanish cs I inst P θ β γ) : PermRows cs I inst P u θ β γ := by
  have hu := hR.usable_lt
  have hmem : ∀ g ∈ permConstraints cs β γ, ∀ j < I.n,
      g.eval ((proverPolys I inst P θ β γ).env I.omega (I.omega ^ j)) = 0 :=
    fun g hg j hj => hv g (mem_constraints_of_perm cs θ β γ g hg) j hj
  refine ⟨fun hnc => ?_, fun hnc => ?_, fun c hc => ?_, fun c hc j hj => ?_⟩
  · -- the first set's product starts at 1
    have h := hmem (Expr.mul Expr.l0 (Expr.sub Expr.one (Expr.product 0 0)))
      (by simp [permConstraints, Nat.pos_iff_ne_zero.1 hnc]) 0 (by omega)
    simp only [Expr.eval, Polys.env, proverPolys, Expr.l0, Expr.one, Expr.sub, pow_zero,
      zpow_zero, mul_one, ← sub_eq_add_neg] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hR.l0
    · simp only [pZ, mul_zero, pow_zero]
      exact (sub_eq_zero.1 h).symm
  · -- the last set's product ends in {0, 1}
    have h := hmem (Expr.mul (Expr.sub (Expr.mul (Expr.product (2 * (cs.perm.length - 1)) 0)
        (Expr.product (2 * (cs.perm.length - 1)) 0)) (Expr.product (2 * (cs.perm.length - 1)) 0))
        Expr.lLast)
      (by simp [permConstraints, Nat.pos_iff_ne_zero.1 hnc]) u hu
    simp only [Expr.eval, Polys.env, proverPolys, Expr.lLast, Expr.sub, zpow_zero, mul_one,
      ← sub_eq_add_neg] at h
    rcases mul_eq_zero.1 h with h | h
    · have h' : pZ I P (cs.perm.length - 1) θ β γ u *
          (pZ I P (cs.perm.length - 1) θ β γ u - 1) = 0 := by
        simp only [pZ]
        linear_combination h
      rcases mul_eq_zero.1 h' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (sub_eq_zero.1 h')
    · exact absurd h hR.lLast
  · -- consecutive sets chain at row 0
    have h := hmem (Expr.mul (Expr.sub (Expr.product (2 * (c + 1)) 0)
        (Expr.product (2 * c) cs.lastRot)) Expr.l0)
      (by
        simp only [permConstraints, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inr ⟨c, by omega, rfl⟩)) 0 (by omega)
    simp only [Expr.eval, Polys.env, proverPolys, Expr.l0, Expr.sub, pow_zero, zpow_zero,
      one_mul, ← sub_eq_add_neg, hlast] at h
    rcases mul_eq_zero.1 h with h | h
    · simp only [pZ, pow_zero]
      exact sub_eq_zero.1 h
    · exact absurd h hR.l0
  · -- each set's step on every usable row
    have hmemc : Expr.mul (Expr.sub (permLeft β γ (0 + ((cs.perm.take c).map List.length).sum)
          (cs.perm.getD c []) (Expr.product (2 * (0 + c)) 1))
        (permRight β γ cs.delta (0 + ((cs.perm.take c).map List.length).sum) (cs.perm.getD c [])
          (Expr.product (2 * (0 + c)) 0))) Expr.active ∈ permConstraints cs β γ := by
      simp only [permConstraints]
      exact List.mem_append.2 (Or.inr (mem_permSets β γ cs.delta 0 0 cs.perm c hc))
    have h := hmem _ hmemc j (by omega)
    simp only [Expr.eval, Expr.sub, Expr.active, Expr.one, Expr.lLast, Expr.lBlind,
      eval_permLeft_set cs I inst P θ β γ c hc j,
      eval_permRight_set cs I inst P θ β γ c hc j (hX j hj), ← sub_eq_add_neg] at h
    simp only [Polys.env, proverPolys] at h
    rcases mul_eq_zero.1 h with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (hR.active j hj)

/-! ## Telescoping over all cells -/

omit [Field F] in
theorem prod_perm_cells {M : Type*} [CommMonoid M] (cs : CS F m) (u : ℕ) (f : ℕ → ℕ → M) :
    ∏ c ∈ range cs.perm.length, ∏ i ∈ range u, ∏ j ∈ range (permWidth cs c),
        f (permOff cs c + j) i =
      ∏ col ∈ range cs.perm.flatten.length, ∏ i ∈ range u, f col i := by
  rw [← prod_flatten_offsets (fun col => ∏ i ∈ range u, f col i) cs.perm]
  exact prod_congr rfl fun c _ => prod_comm

/-- **The grand product over all cells.** The products of the `σ` factors and of the identity
factors over every column and usable row agree, or an identity factor vanishes. -/
theorem perm_product (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (u : ℕ)
    (θ β γ : F) (h : PermRows cs I inst P u θ β γ) (hnc : 0 < cs.perm.length) :
    (∏ col ∈ range cs.perm.flatten.length, ∏ j ∈ range u, sigFac cs I inst P β γ col j =
      ∏ col ∈ range cs.perm.flatten.length, ∏ j ∈ range u, idFac cs I inst P β γ col j) ∨
    ∃ col < cs.perm.flatten.length, ∃ j < u, idFac cs I inst P β γ col j = 0 := by
  let Z : ℕ → ℕ → F := fun c i =>
    if c < cs.perm.length then pZ I P c θ β γ i else pZ I P (cs.perm.length - 1) θ β γ u
  have key := Zcash.Snark.chunkedGrandProduct_eq_or_cell_eq_zero Z
    (fun c i j => idFac cs I inst P β γ (permOff cs c + j) i)
    (fun c i j => sigFac cs I inst P β γ (permOff cs c + j) i) (permWidth cs)
    (nc := cs.perm.length) (m := u)
    (fun c hc i hi => by
      have e1 : Z c (i + 1) = pZ I P c θ β γ (i + 1) := if_pos hc
      have e2 : Z c i = pZ I P c θ β γ i := if_pos hc
      rw [e1, e2]
      exact h.step c hc i hi)
    (fun c hc => by
      have e2 : Z c u = pZ I P c θ β γ u := if_pos hc
      rw [e2]
      by_cases hc' : c + 1 < cs.perm.length
      · have e1 : Z (c + 1) 0 = pZ I P (c + 1) θ β γ 0 := if_pos hc'
        rw [e1]
        exact h.chain c hc'
      · have e1 : Z (c + 1) 0 = pZ I P (cs.perm.length - 1) θ β γ u := if_neg hc'
        rw [e1, show cs.perm.length - 1 = c by omega])
    (by
      have e : Z 0 0 = pZ I P 0 θ β γ 0 := if_pos hnc
      rw [e]
      exact h.z0 hnc)
    (by
      have e : Z cs.perm.length 0 = pZ I P (cs.perm.length - 1) θ β γ u := if_neg (lt_irrefl _)
      rw [e]
      exact h.zend hnc)
  rcases key with heq | ⟨c, hc, i, hi, j, hj, h0⟩
  · left
    rw [← prod_perm_cells cs u (fun col i => sigFac cs I inst P β γ col i),
      ← prod_perm_cells cs u (fun col i => idFac cs I inst P β γ col i)]
    exact heq
  · right
    exact ⟨permOff cs c + j,
      offset_lt_length _ _ _ (mem_range.1 hc) (mem_range.1 hj), i, mem_range.1 hi, h0⟩

/-! ## Schwartz–Zippel for pairs, over any field -/

theorem multiset_eq_of_prod_X_add_C_eq {R : Type*} [CommRing R] [IsDomain R] {s t : Multiset R}
    (h : (s.map fun a => (X + C a : R[X])).prod = (t.map fun a => X + C a).prod) : s = t := by
  have key : ∀ M : Multiset R,
      (M.map fun a => (X + C a : R[X])).prod = ((M.map Neg.neg).map fun a => X - C a).prod := by
    intro M
    rw [Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun a _ => by simp [sub_eq_add_neg]
  have h' := congrArg Polynomial.roots h
  rw [key s, key t, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at h'
  exact Multiset.map_injective neg_injective h'

/-- `∏_{(v, a)} (Y + v + a X)`, a polynomial in `Y` over `F[X]`. -/
def pairProd (M : Multiset (F × F)) : F[X][X] :=
  (M.map fun p => (X + C (C p.1 + C p.2 * X) : F[X][X])).prod

theorem pairProd_inj {S T : Multiset (F × F)} (h : pairProd S = pairProd T) : S = T := by
  have hlin : Function.Injective fun p : F × F => (C p.1 + C p.2 * X : F[X]) := by
    intro p q hpq
    have h0 := congrArg (fun r : F[X] => r.coeff 0) hpq
    have h1 := congrArg (fun r : F[X] => r.coeff 1) hpq
    simp at h0 h1
    exact Prod.ext h0 h1
  apply Multiset.map_injective hlin
  apply multiset_eq_of_prod_X_add_C_eq
  rw [Multiset.map_map, Multiset.map_map]
  exact h

theorem natDegree_coeff_pairProd_le (M : Multiset (F × F)) :
    ∀ k, ((pairProd M).coeff k).natDegree ≤ Multiset.card M := by
  induction M using Multiset.induction_on with
  | empty =>
    intro k
    simp only [pairProd, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, coeff_one]
    split_ifs <;> simp
  | cons p M ih =>
    intro k
    simp only [pairProd, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    rw [add_mul, coeff_add, coeff_C_mul]
    have hp : (C p.1 + C p.2 * X : F[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    rcases k with _ | k
    · rw [coeff_X_mul_zero, zero_add]
      exact natDegree_mul_le.trans (by have := ih 0; omega)
    · rw [coeff_X_mul]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · have := ih k
        omega
      · exact natDegree_mul_le.trans (by have := ih (k + 1); omega)

theorem map_pairProd (M : Multiset (F × F)) (β : F) :
    (pairProd M).map (evalRingHom β) =
      ((M.map fun p => p.1 + β * p.2).map fun a => (X + C a : F[X])).prod := by
  rw [pairProd, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun p _ => by
    simp only [Function.comp_apply, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
      coe_evalRingHom, eval_add, eval_C, eval_mul, eval_X]
    rw [mul_comm]

/-- **Schwartz–Zippel for pairs.** If two multisets of pairs `(v, a)` of the same size `N` differ,
at most `N` values of `β` make their multisets of `v + β a` agree. -/
theorem card_pair_map_eq_le [Fintype F] [DecidableEq F] {S T : Multiset (F × F)} (hST : S ≠ T)
    (hcard : Multiset.card S = Multiset.card T) :
    (univ.filter fun β : F =>
      S.map (fun p => p.1 + β * p.2) = T.map (fun p => p.1 + β * p.2)).card ≤
      Multiset.card S := by
  obtain ⟨k, hk⟩ : ∃ k, (pairProd S - pairProd T).coeff k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hST (pairProd_inj (sub_eq_zero.1 (Polynomial.ext fun k => by simpa using hall k)))
  have hdeg : ((pairProd S - pairProd T).coeff k).natDegree ≤ Multiset.card S := by
    rw [coeff_sub]
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_coeff_pairProd_le S k) ?_)
    rw [hcard]
    exact natDegree_coeff_pairProd_le T k
  calc (univ.filter fun β : F =>
          S.map (fun p => p.1 + β * p.2) = T.map (fun p => p.1 + β * p.2)).card
      ≤ (univ.filter fun β : F => ((pairProd S - pairProd T).coeff k).eval β = 0).card := by
        apply card_le_card
        intro β hβ
        simp only [mem_filter, mem_univ, true_and] at hβ ⊢
        have hmap : (pairProd S - pairProd T).map (evalRingHom β) = 0 := by
          rw [Polynomial.map_sub, map_pairProd, map_pairProd, hβ, sub_self]
        have h0 := congrArg (fun r : F[X] => r.coeff k) hmap
        simpa [Polynomial.coeff_map] using h0
    _ ≤ ((pairProd S - pairProd T).coeff k).natDegree := card_roots_le _ hk
    _ ≤ Multiset.card S := hdeg

/-! ## Counting the bad challenges -/

/-- The cells' pairs `(value, name of σ x)`. -/
def permS (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (u : ℕ) (σ : Equiv.Perm (PermCell cs u))
    (P : Prover F m) : Multiset (F × F) :=
  univ.val.map fun x : PermCell cs u =>
    (permVal cs I inst P.hidden P.advice x.1 x.2, cellName cs I u (σ x))

/-- The cells' pairs `(value, name)`. -/
def permT (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (u : ℕ) (P : Prover F m) :
    Multiset (F × F) :=
  univ.val.map fun x : PermCell cs u =>
    (permVal cs I inst P.hidden P.advice x.1 x.2, cellName cs I u x)

/-- `β` is bad: it merges the two multisets of `value + β name`. -/
def PermBetaBad (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (u : ℕ)
    (σ : Equiv.Perm (PermCell cs u)) (P : Prover F m) (β : F) : Prop :=
  (permS cs I inst u σ P).map (fun p => p.1 + β * p.2) =
    (permT cs I inst u P).map (fun p => p.1 + β * p.2)

/-- `γ` is bad (after `β`): it cancels an identity factor, or it is a root of the difference of
the two products that a good `β` leaves nonzero. -/
def PermGammaBad (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (u : ℕ)
    (σ : Equiv.Perm (PermCell cs u)) (P : Prover F m) (β γ : F) : Prop :=
  (∃ x : PermCell cs u,
    permVal cs I inst P.hidden P.advice x.1 x.2 + β * cellName cs I u x + γ = 0) ∨
    ((permS cs I inst u σ P).map (fun p => p.1 + β * p.2) ≠
        (permT cs I inst u P).map (fun p => p.1 + β * p.2) ∧
      (((permS cs I inst u σ P).map (fun p => p.1 + β * p.2)).map fun v => γ + v).prod =
        (((permT cs I inst u P).map (fun p => p.1 + β * p.2)).map fun v => γ + v).prod)

theorem prod_range_cells {M : Type*} [CommMonoid M] (W u : ℕ) (f : ℕ → ℕ → M) :
    ∏ col ∈ range W, ∏ j ∈ range u, f col j = ∏ x : Fin W × Fin u, f x.1 x.2 := by
  rw [Fintype.prod_prod_type, Finset.prod_range (fun col => ∏ j ∈ range u, f col j)]
  exact Finset.prod_congr rfl fun col _ => Finset.prod_range _

theorem prod_permS (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (u : ℕ)
    (σ : Equiv.Perm (PermCell cs u)) (hC : I.Copies cs u σ) (P : Prover F m) (β γ : F) :
    (((permS cs I inst u σ P).map (fun p => p.1 + β * p.2)).map fun v => γ + v).prod =
      ∏ x : PermCell cs u, sigFac cs I inst P β γ x.1 x.2 := by
  rw [permS, Multiset.map_map, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp only [Function.comp_apply, sigFac, hC.sigma x]
  ring

theorem prod_permT (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (u : ℕ) (P : Prover F m)
    (β γ : F) :
    (((permT cs I inst u P).map (fun p => p.1 + β * p.2)).map fun v => γ + v).prod =
      ∏ x : PermCell cs u, idFac cs I inst P β γ x.1 x.2 := by
  rw [permT, Multiset.map_map, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp only [Function.comp_apply, idFac, cellName]
  ring

/-- **The permutation argument on the rows.** If the constraints vanish on the domain, `β` or
`γ` is bad. -/
theorem perm_chain (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (u : ℕ)
    (σ : Equiv.Perm (PermCell cs u)) (hR : I.Rows u) (hC : I.Copies cs u σ) (P : Prover F m)
    (θ β γ : F) (hv : ConstraintsVanish cs I inst P θ β γ) (hnc : 0 < cs.perm.length) :
    PermBetaBad cs I inst u σ P β ∨ PermGammaBad cs I inst u σ P β γ := by
  have hrows := perm_rows cs I inst P u hR hC.lastRot hC.xId θ β γ hv
  rcases perm_product cs I inst P u θ β γ hrows hnc with heq | ⟨col, hcol, j, hj, h0⟩
  · rw [prod_range_cells, prod_range_cells] at heq
    have hcells : (((permS cs I inst u σ P).map (fun p => p.1 + β * p.2)).map fun v => γ + v).prod =
        (((permT cs I inst u P).map (fun p => p.1 + β * p.2)).map fun v => γ + v).prod := by
      rw [prod_permS cs I inst u σ hC P, prod_permT cs I inst u P]
      exact heq
    by_cases hb : PermBetaBad cs I inst u σ P β
    · exact Or.inl hb
    · exact Or.inr (Or.inr ⟨hb, hcells⟩)
  · refine Or.inr (Or.inl ⟨(⟨col, hcol⟩, ⟨j, hj⟩), ?_⟩)
    simp only [idFac] at h0
    simp only [cellName]
    linear_combination h0

theorem card_permS (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (u : ℕ)
    (σ : Equiv.Perm (PermCell cs u)) (P : Prover F m) :
    Multiset.card (permS cs I inst u σ P) = cs.perm.flatten.length * u := by
  simp [permS]

theorem card_permT (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (u : ℕ) (P : Prover F m) :
    Multiset.card (permT cs I inst u P) = cs.perm.flatten.length * u := by
  simp [permT]

open Classical in
/-- At most `N` bad values of `β`, if the two multisets of pairs differ. -/
theorem card_permBetaBad_le [Fintype F] [DecidableEq F] (cs : CS F m) (I : Index F)
    (inst : ℕ → F[X]) (u : ℕ) (σ : Equiv.Perm (PermCell cs u)) (P : Prover F m)
    (hST : permS cs I inst u σ P ≠ permT cs I inst u P) :
    (univ.filter fun β : F => PermBetaBad cs I inst u σ P β).card ≤
      cs.perm.flatten.length * u := by
  refine (card_le_card ?_).trans ((card_pair_map_eq_le hST
    (by rw [card_permS, card_permT])).trans (card_permS cs I inst u σ P).le)
  intro β hβ
  simp only [mem_filter, mem_univ, true_and, PermBetaBad] at hβ ⊢
  exact hβ

open Classical in
/-- At most `2N` bad values of `γ` for each `β`. -/
theorem card_permGammaBad_le [Fintype F] [DecidableEq F] (cs : CS F m) (I : Index F)
    (inst : ℕ → F[X]) (u : ℕ) (σ : Equiv.Perm (PermCell cs u)) (P : Prover F m) (β : F) :
    (univ.filter fun γ : F => PermGammaBad cs I inst u σ P β γ).card ≤
      2 * (cs.perm.flatten.length * u) := by
  have h1 : (univ.filter fun γ : F => ∃ x : PermCell cs u,
      permVal cs I inst P.hidden P.advice x.1 x.2 + β * cellName cs I u x + γ = 0).card ≤
      cs.perm.flatten.length * u := by
    calc _ ≤ (univ.image fun x : PermCell cs u =>
          -(permVal cs I inst P.hidden P.advice x.1 x.2 + β * cellName cs I u x)).card := by
          apply card_le_card
          intro γ hγ
          simp only [mem_filter, mem_univ, true_and] at hγ
          obtain ⟨x, hx⟩ := hγ
          exact mem_image.2 ⟨x, mem_univ _, by linear_combination -hx⟩
      _ ≤ (univ : Finset (PermCell cs u)).card := card_image_le
      _ = cs.perm.flatten.length * u := by simp
  have h2 : (univ.filter fun γ : F =>
      (permS cs I inst u σ P).map (fun p => p.1 + β * p.2) ≠
          (permT cs I inst u P).map (fun p => p.1 + β * p.2) ∧
        (((permS cs I inst u σ P).map (fun p => p.1 + β * p.2)).map fun v => γ + v).prod =
          (((permT cs I inst u P).map (fun p => p.1 + β * p.2)).map fun v => γ + v).prod).card ≤
      cs.perm.flatten.length * u := by
    by_cases hST : (permS cs I inst u σ P).map (fun p => p.1 + β * p.2) =
        (permT cs I inst u P).map (fun p => p.1 + β * p.2)
    · refine (card_le_card (t := ∅) ?_).trans (by simp)
      intro γ hγ
      simp only [mem_filter, mem_univ, true_and] at hγ
      exact absurd hST hγ.1
    · have hIW := Zcash.Snark.card_eval_prod_eq_le hST
      refine (card_le_card ?_).trans (hIW.trans (by simp [card_permS, card_permT]))
      intro γ hγ
      simp only [mem_filter, mem_univ, true_and] at hγ ⊢
      exact hγ.2
  calc (univ.filter fun γ : F => PermGammaBad cs I inst u σ P β γ).card
      ≤ ((univ.filter fun γ : F => ∃ x : PermCell cs u,
            permVal cs I inst P.hidden P.advice x.1 x.2 + β * cellName cs I u x + γ = 0) ∪
          univ.filter fun γ : F =>
            (permS cs I inst u σ P).map (fun p => p.1 + β * p.2) ≠
                (permT cs I inst u P).map (fun p => p.1 + β * p.2) ∧
              (((permS cs I inst u σ P).map (fun p => p.1 + β * p.2)).map fun v => γ + v).prod =
                (((permT cs I inst u P).map (fun p => p.1 + β * p.2)).map
                  fun v => γ + v).prod).card := by
        apply card_le_card
        intro γ hγ
        simp only [mem_filter, mem_univ, true_and, mem_union, PermGammaBad] at hγ ⊢
        exact hγ
    _ ≤ _ := card_union_le _ _
    _ ≤ cs.perm.flatten.length * u + cs.perm.flatten.length * u := Nat.add_le_add h1 h2
    _ = 2 * (cs.perm.flatten.length * u) := by ring

open Classical in
theorem card_chal_permBetaBad_le [Fintype F] [DecidableEq F] (cs : CS F m) (I : Index F)
    (inst : ℕ → F[X]) (u : ℕ) (σ : Equiv.Perm (PermCell cs u)) (P : Prover F m)
    (hST : permS cs I inst u σ P ≠ permT cs I inst u P) :
    (univ.filter fun c : Chal F => PermBetaBad cs I inst u σ P c.1.1.1.2).card ≤
      Fintype.card (((F × F) × F) × F) * (cs.perm.flatten.length * u) := by
  rw [card_chal_beta (fun t => PermBetaBad cs I inst u σ P t.2)]
  calc _ ≤ Fintype.card F * (cs.perm.flatten.length * u) * Fintype.card ((F × F) × F) :=
        Nat.mul_le_mul_right _ (card_filter_prod_le (fun t : F × F => PermBetaBad cs I inst u σ P t.2)
          _ fun _ => card_permBetaBad_le cs I inst u σ P hST)
    _ = Fintype.card (((F × F) × F) × F) * (cs.perm.flatten.length * u) := by
        simp only [Fintype.card_prod]
        ring

open Classical in
theorem card_chal_permGammaBad_le [Fintype F] [DecidableEq F] (cs : CS F m) (I : Index F)
    (inst : ℕ → F[X]) (u : ℕ) (σ : Equiv.Perm (PermCell cs u)) (P : Prover F m) :
    (univ.filter fun c : Chal F => PermGammaBad cs I inst u σ P c.1.1.1.2 c.1.1.2).card ≤
      Fintype.card (((F × F) × F) × F) * (2 * (cs.perm.flatten.length * u)) := by
  rw [card_chal_gamma (fun b => PermGammaBad cs I inst u σ P b.1.2 b.2)]
  calc _ ≤ Fintype.card (F × F) * (2 * (cs.perm.flatten.length * u)) * Fintype.card (F × F) :=
        Nat.mul_le_mul_right _ (card_filter_prod_le
          (fun b : (F × F) × F => PermGammaBad cs I inst u σ P b.1.2 b.2) _
          fun t => card_permGammaBad_le cs I inst u σ P t.2)
    _ = Fintype.card (((F × F) × F) × F) * (2 * (cs.perm.flatten.length * u)) := by
        simp only [Fintype.card_prod]
        ring

open Classical in
/-- **The permutation argument, as a count.** The challenges on which every constraint vanishes
on the domain although some copy constraint fails number at most `|F|^4 · 3N`, `N` the number
of cells. -/
theorem card_vanish_not_copies [Fintype F] [DecidableEq F] (cs : CS F m) (I : Index F)
    (inst : ℕ → F[X]) (u : ℕ) (σ : Equiv.Perm (PermCell cs u)) (hR : I.Rows u)
    (hC : I.Copies cs u σ) (P : Prover F m) :
    (univ.filter fun c : Chal F =>
        ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) ∧
          ¬ CopiesHold cs I inst u σ P.hidden P.advice).card ≤
      Fintype.card (((F × F) × F) × F) * (3 * (cs.perm.flatten.length * u)) := by
  classical
  by_cases hcp : CopiesHold cs I inst u σ P.hidden P.advice
  · simp [hcp]
  -- the two multisets of pairs differ, or the copy constraints would hold
  have hST : permS cs I inst u σ P ≠ permT cs I inst u P := by
    intro h
    exact hcp fun x y hxy => Zcash.Snark.perm_copy_constraints σ hC.name_inj
      (fun x : PermCell cs u => permVal cs I inst P.hidden P.advice x.1 x.2) h.symm hxy
  have hW : 0 < cs.perm.flatten.length := by
    by_contra h0
    exact hcp fun x => absurd x.1.isLt (by omega)
  have hnc : 0 < cs.perm.length := by
    rcases hp : cs.perm with _ | ⟨l, ls⟩
    · rw [hp] at hW
      simp at hW
    · simp
  have hsub : (univ.filter fun c : Chal F =>
        ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) ∧
          ¬ CopiesHold cs I inst u σ P.hidden P.advice) ⊆
      (univ.filter fun c : Chal F => PermBetaBad cs I inst u σ P c.1.1.1.2) ∪
        univ.filter fun c : Chal F => PermGammaBad cs I inst u σ P c.1.1.1.2 c.1.1.2 := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    simp only [mem_union, mem_filter, mem_univ, true_and]
    exact perm_chain cs I inst u σ hR hC P _ _ _ hc.1 hnc
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ Fintype.card (((F × F) × F) × F) * (cs.perm.flatten.length * u) +
          Fintype.card (((F × F) × F) × F) * (2 * (cs.perm.flatten.length * u)) :=
        Nat.add_le_add (card_chal_permBetaBad_le cs I inst u σ P hST)
          (card_chal_permGammaBad_le cs I inst u σ P)
    _ = Fintype.card (((F × F) × F) × F) * (3 * (cs.perm.flatten.length * u)) := by ring

/-- The permutation argument's error, `3 N / |F|`, `N = W u` the number of cells. -/
def permError [Fintype F] (cs : CS F m) (u : ℕ) : ℝ :=
  ((3 * (cs.perm.flatten.length * u) : ℕ) : ℝ) / Fintype.card F

open Classical in
/-- **The permutation argument.** The challenges on which every constraint vanishes on the
domain although some copy constraint fails are at most a `3N / |F|` fraction. -/
theorem copies_sound [Fintype F] [DecidableEq F] (cs : CS F m) (I : Index F) (inst : ℕ → F[X])
    (u : ℕ) (σ : Equiv.Perm (PermCell cs u)) (hR : I.Rows u) (hC : I.Copies cs u σ)
    (P : Prover F m) :
    ((univ.filter fun c : Chal F =>
        ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) ∧
          ¬ CopiesHold cs I inst u σ P.hidden P.advice).card : ℝ) ≤
      permError cs u * Fintype.card (Chal F) :=
  card_le_frac _ _ (card_vanish_not_copies cs I inst u σ hR hC P)

open Classical in
/-- **The copy constraints, from halo2's verifier.** For every bounded prover, the challenges on
which halo2's verifier accepts although a copy constraint fails (for the round-1 polynomials) are
at most a `(N_c - 1 + D_E) / |F| + 3N / |F|` fraction, `N_c` the number of constraints. -/
theorem copies_knowledge [Fintype F] [DecidableEq F] (cs : CS F m) (I : Index F)
    (inst : ℕ → F[X]) (u : ℕ) (σ : Equiv.Perm (PermCell cs u)) (hI : I.Degrees) (hR : I.Rows u)
    (hC : I.Copies cs u σ) (hinst : ∀ c, (inst c).natDegree < I.n) (P : Prover F m)
    (hP : P.Bounded I.n I.d) :
    ((univ.filter fun c : Chal F =>
        acceptH2 cs I inst P c ∧ ¬ CopiesHold cs I inst u σ P.hidden P.advice).card : ℝ) ≤
      (vanishingError cs I + permError cs u) * Fintype.card (Chal F) := by
  classical
  calc _ ≤ (((univ.filter fun c : Chal F => acceptH2 cs I inst P c ∧
          ¬ ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c)) ∪
        univ.filter fun c : Chal F =>
          ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) ∧
            ¬ CopiesHold cs I inst u σ P.hidden P.advice).card : ℝ) := by
        refine Nat.cast_le.2 (card_le_card ?_)
        intro c hc
        simp only [mem_filter, mem_univ, true_and] at hc
        simp only [mem_union, mem_filter, mem_univ, true_and]
        by_cases hv : ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c)
        · exact Or.inr ⟨hv, hc.2⟩
        · exact Or.inl ⟨hc.1, hv⟩
    _ ≤ ((univ.filter fun c : Chal F => acceptH2 cs I inst P c ∧
          ¬ ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c)).card : ℝ) +
        ((univ.filter fun c : Chal F =>
          ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) ∧
            ¬ CopiesHold cs I inst u σ P.hidden P.advice).card : ℝ) := by
        exact_mod_cast card_union_le _ _
    _ ≤ vanishingError cs I * Fintype.card (Chal F) + permError cs u * Fintype.card (Chal F) :=
        add_le_add (vanishing_sound cs I inst hI hinst P hP) (copies_sound cs I inst u σ hR hC P)
    _ = (vanishingError cs I + permError cs u) * Fintype.card (Chal F) := by ring

end DeltaLean
