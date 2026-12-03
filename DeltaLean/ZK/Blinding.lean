import Mathlib

/-!
# Zero knowledge, part 1: blinding rows

halo2 commits to a column through the polynomial of degree below `n` that takes the column's row
values at `ω^0, …, ω^{n-1}` (`colPoly`; `EvaluationDomain::lagrange_to_coeff`). In every column
it commits to, the prover fills some rows, the *blinding rows*, with fresh uniform values
(`plonk/prover.rs`, `lookup/prover.rs`, `permutation/prover.rs`). The proof then reveals the
column's values at a few points outside the domain: its rotations of `x` and, through the
multiopen argument, `x₃`.

* `exists_blinding`: if the points `Z` are outside the domain (`z^n ≠ 1`) and there are no more of
  them than blinding rows `B`, then the blinding values alone reach every vector of evaluations
  at `Z`. The proof is explicit: for a target `e`, the polynomial `q = ν s`, where `ν` vanishes at
  the rows outside `B` and `s` interpolates `e(z) / ν(z)` on `Z`, has degree below `n`. So `q` is
  the column polynomial of its own row values, which are zero outside `B`.
* `card_blinding_preimages`: whatever the other rows hold, every evaluation vector has exactly
  `|F|^(|B| - |Z|)` blinding preimages. The evaluations at `Z` are therefore uniform, and their
  distribution doesn't depend on the witness (`card_blinding_preimages_eq`).
* `exists_blinding_shift`: the form the program-hiding proof uses. When the other rows change
  from `v` to `v'`, one fixed shift of the blinding values keeps every evaluation at `Z`.
* `blinding_tight`: the count can't be lowered. With more points than blinding rows (and at most
  `n` points), some witness rows give evaluation vectors that the all-zero rows never give.

`card_fiber_of_surjective` is the counting tool: a surjective linear map between finite vector
spaces has fibers of equal size.
-/

open Finset Polynomial

noncomputable section

namespace DeltaLean
namespace ZK

section Fiber

/-- Every fiber of a surjective linear map `V → W` over a finite field `K` has
`|K|^(dim V - dim W)` elements. -/
theorem card_fiber_of_surjective {K V W : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Fintype V] [FiniteDimensional K V] [AddCommGroup W] [Module K W]
    (L : V →ₗ[K] W) (hL : Function.Surjective L) (w : W) [DecidablePred fun v => L v = w] :
    (univ.filter fun v => L v = w).card =
      Fintype.card K ^ (Module.finrank K V - Module.finrank K W) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hL w
  -- The fiber is a translate of the kernel.
  have h1 : (univ.filter fun v => L v = w).card = Fintype.card (LinearMap.ker L) := by
    rw [Fintype.card_subtype]
    refine Finset.card_equiv (Equiv.subRight v₀) fun v => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.subRight_apply, LinearMap.mem_ker, map_sub,
      hv₀, sub_eq_zero]
  have h2 : Module.finrank K (LinearMap.ker L) = Module.finrank K V - Module.finrank K W := by
    have := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.2 hL, finrank_top] at this
    omega
  rw [h1, Module.card_eq_pow_finrank (K := K), h2]

end Fiber

variable {F : Type*} [Field F] {n : ℕ}

/-- The row values of a column whose blinding rows `B` hold `s` and whose other rows hold `v`
(the entries of `v` on `B` are ignored). -/
def fill (B : Finset (Fin n)) (v : Fin n → F) (s : B → F) : Fin n → F :=
  fun i => if h : i ∈ B then s ⟨i, h⟩ else v i

/-- The column polynomial: the interpolant of degree below `n` of the row values at the
`ω^i`. -/
def colPoly (ω : F) (B : Finset (Fin n)) (v : Fin n → F) (s : B → F) : F[X] :=
  Lagrange.interpolate univ (fun i : Fin n => ω ^ (i : ℕ)) (fill B v s)

theorem fill_add (B : Finset (Fin n)) (v v' : Fin n → F) (s s' : B → F) :
    fill B (v + v') (s + s') = fill B v s + fill B v' s' := by
  funext i
  simp only [fill, Pi.add_apply]
  split_ifs <;> rfl

theorem fill_smul (B : Finset (Fin n)) (c : F) (v : Fin n → F) (s : B → F) :
    fill B (c • v) (c • s) = c • fill B v s := by
  funext i
  simp only [fill, Pi.smul_apply]
  split_ifs <;> rfl

theorem colPoly_add (ω : F) (B : Finset (Fin n)) (v v' : Fin n → F) (s s' : B → F) :
    colPoly ω B (v + v') (s + s') = colPoly ω B v s + colPoly ω B v' s' := by
  rw [colPoly, fill_add, map_add]
  rfl

theorem colPoly_smul (ω : F) (B : Finset (Fin n)) (c : F) (v : Fin n → F) (s : B → F) :
    colPoly ω B (c • v) (c • s) = c • colPoly ω B v s := by
  rw [colPoly, fill_smul, map_smul]
  rfl

/-- The column whose rows are `v` off `B` and `s` on `B` is the sum of the column with `v` and
zero blinding values and the column that is zero off `B`. -/
theorem colPoly_split (ω : F) (B : Finset (Fin n)) (v : Fin n → F) (s : B → F) :
    colPoly ω B v s = colPoly ω B v 0 + colPoly ω B 0 s := by
  have := colPoly_add ω B v 0 0 s
  rwa [add_zero, zero_add] at this

/-- **The blinding rows reach every evaluation vector.** Let `ω` be a primitive `n`-th root of
unity, `B` a set of rows and `Z` a set of points outside the domain with `|Z| ≤ |B|`. For every
target `e`, some values on `B` (and zeros elsewhere) give a column polynomial that takes the value
`e z` at every `z ∈ Z`. -/
theorem exists_blinding {ω : F} (hω : IsPrimitiveRoot ω n) (B : Finset (Fin n)) (Z : Finset F)
    (hZ : ∀ z ∈ Z, z ^ n ≠ 1) (hcard : Z.card ≤ B.card) (e : F → F) :
    ∃ s : B → F, ∀ z ∈ Z, (colPoly ω B 0 s).eval z = e z := by
  classical
  let dom : Fin n → F := fun i => ω ^ (i : ℕ)
  -- `ν` vanishes at the rows outside `B`, and nowhere on `Z`.
  obtain ⟨ν, hν⟩ : ∃ ν : F[X], ν = Lagrange.nodal Bᶜ dom := ⟨_, rfl⟩
  have hνz : ∀ z ∈ Z, ν.eval z ≠ 0 := by
    intro z hz
    rw [hν, Lagrange.eval_nodal, Finset.prod_ne_zero_iff]
    intro a _ h
    apply hZ z hz
    rw [sub_eq_zero.1 h]
    simp only [dom]
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  -- `σ` interpolates `e / ν` on `Z`; `q = ν σ` takes the values `e` on `Z`.
  obtain ⟨σ, hσ⟩ : ∃ σ : F[X], σ = Lagrange.interpolate Z id fun z => e z / ν.eval z :=
    ⟨_, rfl⟩
  have hinj : Set.InjOn dom ↑(univ : Finset (Fin n)) :=
    fun i _ j _ h => Fin.ext (hω.pow_inj i.2 j.2 h)
  have hdeg : (ν * σ).degree < ↑(#(univ : Finset (Fin n))) := by
    have h1 : σ.degree < ↑(#Z) := by
      rw [hσ]
      exact Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
    have h2 : ν.degree = ↑(#Bᶜ) := by
      rw [hν]
      exact Lagrange.degree_nodal
    have h3 : #Bᶜ + #Z ≤ n := by
      have := B.card_le_univ
      rw [card_compl, Fintype.card_fin] at *
      omega
    rw [degree_mul, h2, card_univ, Fintype.card_fin]
    calc (↑(#Bᶜ) : WithBot ℕ) + σ.degree < ↑(#Bᶜ) + ↑(#Z) :=
          WithBot.add_lt_add_left (WithBot.natCast_ne_bot _) h1
      _ ≤ ↑n := by exact_mod_cast h3
  have hq := Lagrange.eq_interpolate hinj hdeg
  refine ⟨fun b => (ν * σ).eval (dom b), fun z hz => ?_⟩
  have hfill : fill B 0 (fun b : B => (ν * σ).eval (dom b)) = fun i => (ν * σ).eval (dom i) := by
    funext i
    by_cases hi : i ∈ B
    · simp only [fill, hi, dif_pos]
    · have hc : i ∈ Bᶜ := mem_compl.2 hi
      simp only [fill, hi, dif_neg, not_false_eq_true, Pi.zero_apply, eval_mul]
      rw [hν, Lagrange.eval_nodal_at_node hc, zero_mul]
  rw [colPoly, hfill, ← hq, eval_mul]
  have hs : σ.eval z = e z / ν.eval z := by
    have := Lagrange.eval_interpolate_at_node (fun z => e z / ν.eval z) (Set.injOn_id _) hz
    rw [hσ]
    simpa using this
  rw [hs]
  field_simp [hνz z hz]

/-- The evaluations at `Z` of the column that is zero off its blinding rows, as a linear map of
the blinding values. -/
def blindEval (ω : F) (B : Finset (Fin n)) (Z : Finset F) : (B → F) →ₗ[F] (Z → F) where
  toFun s z := (colPoly ω B 0 s).eval z
  map_add' s s' := by
    funext z
    have := colPoly_add ω B 0 0 s s'
    rw [add_zero] at this
    simp only [this, eval_add, Pi.add_apply]
  map_smul' c s := by
    funext z
    have := colPoly_smul ω B c 0 s
    rw [smul_zero] at this
    simp only [this, eval_smul, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]

theorem blindEval_surjective {ω : F} (hω : IsPrimitiveRoot ω n) (B : Finset (Fin n))
    (Z : Finset F) (hZ : ∀ z ∈ Z, z ^ n ≠ 1) (hcard : Z.card ≤ B.card) :
    Function.Surjective (blindEval ω B Z) := by
  classical
  intro e
  obtain ⟨s, hs⟩ := exists_blinding hω B Z hZ hcard fun z => if h : z ∈ Z then e ⟨z, h⟩ else 0
  refine ⟨s, funext fun z => ?_⟩
  simp only [blindEval, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hs z z.2, dif_pos z.2]

/-- **Counting form.** Whatever the other rows hold, every vector of evaluations at `Z` has
exactly `|F|^(|B| - |Z|)` preimages among the values of the blinding rows. -/
theorem card_blinding_preimages [Fintype F] [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω n)
    (B : Finset (Fin n)) (Z : Finset F) (hZ : ∀ z ∈ Z, z ^ n ≠ 1) (hcard : Z.card ≤ B.card)
    (v : Fin n → F) (e : Z → F) :
    (univ.filter fun s : B → F => ∀ z : Z, (colPoly ω B v s).eval (z : F) = e z).card =
      Fintype.card F ^ (B.card - Z.card) := by
  classical
  have hfilter : (univ.filter fun s : B → F => ∀ z : Z, (colPoly ω B v s).eval (z : F) = e z) =
      univ.filter fun s => blindEval ω B Z s = fun z => e z - (colPoly ω B v 0).eval (z : F) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, funext_iff]
    refine forall_congr' fun z => ?_
    rw [colPoly_split ω B v s, eval_add, eq_sub_iff_add_eq, add_comm]
    rfl
  rw [hfilter, card_fiber_of_surjective _ (blindEval_surjective hω B Z hZ hcard),
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Fintype.card_coe]

/-- The distribution of the evaluations at `Z` doesn't depend on the other rows. -/
theorem card_blinding_preimages_eq [Fintype F] [DecidableEq F] {ω : F} (hω : IsPrimitiveRoot ω n)
    (B : Finset (Fin n)) (Z : Finset F) (hZ : ∀ z ∈ Z, z ^ n ≠ 1) (hcard : Z.card ≤ B.card)
    (v v' : Fin n → F) (e : Z → F) :
    (univ.filter fun s : B → F => ∀ z : Z, (colPoly ω B v s).eval (z : F) = e z).card =
      (univ.filter fun s : B → F => ∀ z : Z, (colPoly ω B v' s).eval (z : F) = e z).card := by
  rw [card_blinding_preimages hω B Z hZ hcard, card_blinding_preimages hω B Z hZ hcard]

/-- **The shift.** When the other rows change from `v` to `v'`, adding one fixed vector `δ` to
the blinding values keeps the evaluation at every point of `Z`. -/
theorem exists_blinding_shift {ω : F} (hω : IsPrimitiveRoot ω n) (B : Finset (Fin n))
    (Z : Finset F) (hZ : ∀ z ∈ Z, z ^ n ≠ 1) (hcard : Z.card ≤ B.card) (v v' : Fin n → F) :
    ∃ δ : B → F, ∀ s : B → F, ∀ z ∈ Z,
      (colPoly ω B v' (s + δ)).eval z = (colPoly ω B v s).eval z := by
  obtain ⟨δ, hδ⟩ := exists_blinding hω B Z hZ hcard fun z => (colPoly ω B (v - v') 0).eval z
  refine ⟨δ, fun s z hz => ?_⟩
  have h1 := colPoly_add ω B v' (v - v') s 0
  have h2 := colPoly_add ω B v' 0 s δ
  rw [add_sub_cancel, add_zero] at h1
  rw [add_zero] at h2
  rw [h2, h1, eval_add, eval_add, hδ z hz]

/-- **The rule is tight.** If the points `Z` outside the domain outnumber the blinding rows `B`
(and `|Z| ≤ n`), some values `v` of the other rows give evaluation vectors at `Z` that no
blinding values produce from all-zero rows: the evaluations at `Z` then tell `v` from `0` with
certainty. -/
theorem blinding_tight {ω : F} (hω : IsPrimitiveRoot ω n) (B : Finset (Fin n)) (Z : Finset F)
    (hZ : ∀ z ∈ Z, z ^ n ≠ 1) (hBZ : B.card < Z.card) (hZn : Z.card ≤ n) :
    ∃ v : Fin n → F, ∀ s s' : B → F, ∃ z ∈ Z,
      (colPoly ω B v s).eval z ≠ (colPoly ω B 0 s').eval z := by
  classical
  -- The blinding values reach a proper subspace of the evaluation vectors.
  have hrange : LinearMap.range (blindEval ω B Z) ≠ ⊤ := by
    intro htop
    have h1 := LinearMap.finrank_range_le (blindEval ω B Z)
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at h1
    omega
  obtain ⟨e, he⟩ : ∃ e, e ∉ LinearMap.range (blindEval ω B Z) := by
    by_contra h
    apply hrange
    rw [eq_top_iff]
    intro e _
    by_contra he
    exact h ⟨e, he⟩
  -- All `n` rows reach every evaluation vector, `e` included.
  obtain ⟨w, hw⟩ := exists_blinding hω univ Z hZ (by rw [card_univ, Fintype.card_fin]; exact hZn)
    fun z => if h : z ∈ Z then e ⟨z, h⟩ else 0
  let v : Fin n → F := fun i => w ⟨i, mem_univ i⟩
  let a : B → F := fun b => w ⟨(b : Fin n), mem_univ _⟩
  refine ⟨v, fun s s' => ?_⟩
  by_contra hall
  have hall' : ∀ z ∈ Z, (colPoly ω B v s).eval z = (colPoly ω B 0 s').eval z :=
    fun z hz => by_contra fun h => hall ⟨z, hz, h⟩
  apply he
  refine ⟨a - s + s', funext fun z => ?_⟩
  have hv : colPoly ω univ 0 w = colPoly ω B v a := by
    simp only [colPoly]
    congr 1
    funext i
    simp [fill, v, a]
  have h1 := hw z z.2
  rw [dif_pos z.2, hv, colPoly_split, eval_add] at h1
  have h2 := hall' z z.2
  rw [colPoly_split ω B v s, eval_add] at h2
  have hlin : blindEval ω B Z (a - s + s') =
      blindEval ω B Z a - blindEval ω B Z s + blindEval ω B Z s' := by
    rw [map_add, map_sub]
  rw [hlin]
  change (colPoly ω B 0 a).eval (z : F) - (colPoly ω B 0 s).eval (z : F) +
    (colPoly ω B 0 s').eval (z : F) = e z
  linear_combination h1 - h2

end ZK
end DeltaLean
