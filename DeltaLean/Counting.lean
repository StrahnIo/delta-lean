import Mathlib

/-!
# Counting

Every challenge is uniform over a finite field `F`, so a probability is a count: the number of
challenge tuples in an event, divided by the number of tuples. This file holds the two counting
tools the soundness proofs use:

* Schwartz–Zippel for one variable: a nonzero polynomial of degree `d` has at most `d` roots
  (`card_roots_le`), specialised to the two shapes the protocols produce,
  `∑_{j<M} a_j γ^j` (`card_sum_pow_eq_zero_le`) and `E + ∑_{k<K} γ^{k+1} a_k`
  (`card_sum_pow_succ_eq_zero_le`);
* counting a set of pairs fiber by fiber (`card_filter_eq_sum_fiber` and friends).
-/

open Finset Polynomial

noncomputable section

namespace DeltaLean

section Fibers

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Counting a set of pairs fiber by fiber. -/
theorem card_filter_eq_sum_fiber (p : α × β → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ a, (univ.filter fun b => p (a, b)).card := by
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [card_filter]

/-- If every fiber has at most `k` elements, the set has at most `|α| k`. -/
theorem card_filter_prod_le (p : α × β → Prop) [DecidablePred p] (k : ℕ)
    (h : ∀ a, (univ.filter fun b => p (a, b)).card ≤ k) :
    (univ.filter p).card ≤ Fintype.card α * k := by
  rw [card_filter_eq_sum_fiber]
  calc ∑ a, (univ.filter fun b => p (a, b)).card ≤ ∑ _a : α, k := sum_le_sum fun a _ => h a
    _ = Fintype.card α * k := by simp

/-- The real-valued version of `card_filter_prod_le`. -/
theorem card_filter_prod_le_real (p : α × β → Prop) [DecidablePred p] (k : ℝ)
    (h : ∀ a, ((univ.filter fun b => p (a, b)).card : ℝ) ≤ k) :
    ((univ.filter p).card : ℝ) ≤ Fintype.card α * k := by
  rw [card_filter_eq_sum_fiber]
  push_cast
  calc ∑ a, ((univ.filter fun b => p (a, b)).card : ℝ) ≤ ∑ _a : α, k :=
        sum_le_sum fun a _ => h a
    _ = Fintype.card α * k := by simp

/-- An event that depends on the first component only. -/
theorem card_filter_fst (p : α × β → Prop) [DecidablePred p] (q : α → Prop) [DecidablePred q]
    (h : ∀ a b, p (a, b) ↔ q a) :
    (univ.filter p).card = (univ.filter q).card * Fintype.card β := by
  rw [card_filter_eq_sum_fiber, card_filter q, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : q a
  · rw [if_pos ha, one_mul, filter_true_of_mem fun b _ => (h a b).2 ha, card_univ]
  · rw [if_neg ha, zero_mul, card_eq_zero, filter_eq_empty_iff]
    exact fun b _ hb => ha ((h a b).1 hb)

end Fibers

section Roots

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A nonzero polynomial has at most `natDegree` roots in `F`. -/
theorem card_roots_le (p : F[X]) (hp : p ≠ 0) :
    (univ.filter fun x => p.eval x = 0).card ≤ p.natDegree := by
  calc (univ.filter fun x => p.eval x = 0).card ≤ p.roots.toFinset.card := by
        apply card_le_card
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        simp only [Multiset.mem_toFinset]
        exact (mem_roots hp).2 hx
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p

/-- `∑_{j<M} a_j X^j`. -/
def finPoly {M : ℕ} (a : Fin M → F) : F[X] := ∑ j : Fin M, C (a j) * X ^ (j : ℕ)

omit [Fintype F] [DecidableEq F] in
theorem eval_finPoly {M : ℕ} (a : Fin M → F) (γ : F) :
    (finPoly a).eval γ = ∑ j, a j * γ ^ (j : ℕ) := by
  simp only [finPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

omit [Fintype F] [DecidableEq F] in
theorem coeff_finPoly {M : ℕ} (a : Fin M → F) (j0 : Fin M) : (finPoly a).coeff j0 = a j0 := by
  simp only [finPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_eq_single j0 (fun b _ hb => if_neg fun h => hb (Fin.ext h).symm)
    (fun h => absurd (mem_univ j0) h), if_pos rfl]

omit [Fintype F] [DecidableEq F] in
theorem natDegree_finPoly_le {M : ℕ} (a : Fin M → F) : (finPoly a).natDegree ≤ M - 1 := by
  unfold finPoly
  apply natDegree_sum_le_of_forall_le
  intro j _
  have := j.isLt
  exact (natDegree_C_mul_X_pow_le (a j) j).trans (by omega)

/-- Schwartz–Zippel for `∑_{j<M} a_j γ^j`: unless every `a_j` is zero, at most `M - 1` values
of `γ` make it vanish. -/
theorem card_sum_pow_eq_zero_le {M : ℕ} (a : Fin M → F) (ha : ∃ j, a j ≠ 0) :
    (univ.filter fun γ : F => ∑ j, a j * γ ^ (j : ℕ) = 0).card ≤ M - 1 := by
  obtain ⟨j0, hj0⟩ := ha
  have hp : finPoly a ≠ 0 := by
    intro h0
    apply hj0
    rw [← coeff_finPoly a j0, h0, coeff_zero]
  calc (univ.filter fun γ : F => ∑ j, a j * γ ^ (j : ℕ) = 0).card
      ≤ (univ.filter fun γ => (finPoly a).eval γ = 0).card := by
        apply card_le_card
        intro γ hγ
        simp only [mem_filter, mem_univ, true_and, eval_finPoly] at hγ ⊢
        exact hγ
    _ ≤ (finPoly a).natDegree := card_roots_le _ hp
    _ ≤ M - 1 := natDegree_finPoly_le a

/-- `E + ∑_{k<K} a_k X^{k+1}`. -/
def succPoly (E : F) (a : ℕ → F) (K : ℕ) : F[X] := C E + ∑ k ∈ range K, C (a k) * X ^ (k + 1)

omit [Fintype F] [DecidableEq F] in
theorem eval_succPoly (E : F) (a : ℕ → F) (K : ℕ) (γ : F) :
    (succPoly E a K).eval γ = E + ∑ k ∈ range K, γ ^ (k + 1) * a k := by
  simp only [succPoly, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X]
  congr 1
  exact sum_congr rfl fun k _ => mul_comm _ _

omit [Fintype F] [DecidableEq F] in
theorem coeff_succPoly_zero (E : F) (a : ℕ → F) (K : ℕ) : (succPoly E a K).coeff 0 = E := by
  simp only [succPoly, coeff_add, coeff_C_zero, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [sum_eq_zero (fun k _ => if_neg (by omega)), add_zero]

omit [Fintype F] [DecidableEq F] in
theorem coeff_succPoly_succ (E : F) (a : ℕ → F) {K k0 : ℕ} (hk : k0 < K) :
    (succPoly E a K).coeff (k0 + 1) = a k0 := by
  simp only [succPoly, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [if_neg (by omega), zero_add,
    sum_eq_single k0 (fun b _ hb => if_neg (by omega)) (fun h => absurd (mem_range.2 hk) h),
    if_pos rfl]

omit [Fintype F] [DecidableEq F] in
theorem natDegree_succPoly_le (E : F) (a : ℕ → F) (K : ℕ) : (succPoly E a K).natDegree ≤ K := by
  unfold succPoly
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    have : k < K := mem_range.1 hk
    exact (natDegree_C_mul_X_pow_le (a k) (k + 1)).trans (by omega)

/-- Schwartz–Zippel for `E + ∑_{k<K} γ^{k+1} a_k`: unless `E` and every `a_k` are zero, at
most `K` values of `γ` make it vanish. -/
theorem card_sum_pow_succ_eq_zero_le (E : F) (a : ℕ → F) (K : ℕ)
    (h : ¬ (E = 0 ∧ ∀ k < K, a k = 0)) :
    (univ.filter fun γ : F => E + ∑ k ∈ range K, γ ^ (k + 1) * a k = 0).card ≤ K := by
  have hp : succPoly E a K ≠ 0 := by
    intro h0
    apply h
    refine ⟨?_, fun k hk => ?_⟩
    · rw [← coeff_succPoly_zero E a K, h0, coeff_zero]
    · rw [← coeff_succPoly_succ E a hk, h0, coeff_zero]
  calc (univ.filter fun γ : F => E + ∑ k ∈ range K, γ ^ (k + 1) * a k = 0).card
      ≤ (univ.filter fun γ => (succPoly E a K).eval γ = 0).card := by
        apply card_le_card
        intro γ hγ
        simp only [mem_filter, mem_univ, true_and, eval_succPoly] at hγ ⊢
        exact hγ
    _ ≤ (succPoly E a K).natDegree := card_roots_le _ hp
    _ ≤ K := natDegree_succPoly_le E a K

/-- A union bound: the points where one of `K` polynomials of degree at most `D` vanishes
without being zero. -/
theorem card_exists_roots_le (K D : ℕ) (P : ℕ → F[X]) (hD : ∀ k < K, (P k).natDegree ≤ D) :
    (univ.filter fun x : F => ∃ k < K, P k ≠ 0 ∧ (P k).eval x = 0).card ≤ K * D := by
  calc (univ.filter fun x : F => ∃ k < K, P k ≠ 0 ∧ (P k).eval x = 0).card
      ≤ ((range K).biUnion fun k => univ.filter fun x : F => P k ≠ 0 ∧ (P k).eval x = 0).card := by
        apply card_le_card
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        obtain ⟨k, hk, h1, h2⟩ := hx
        simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
        exact ⟨k, hk, h1, h2⟩
    _ ≤ ∑ k ∈ range K, (univ.filter fun x : F => P k ≠ 0 ∧ (P k).eval x = 0).card :=
        card_biUnion_le
    _ ≤ ∑ _k ∈ range K, D := by
        apply sum_le_sum
        intro k hk
        by_cases h0 : P k = 0
        · simp [h0]
        · calc (univ.filter fun x : F => P k ≠ 0 ∧ (P k).eval x = 0).card
              ≤ (univ.filter fun x : F => (P k).eval x = 0).card := by
                apply card_le_card
                intro x hx
                simp only [mem_filter, mem_univ, true_and] at hx ⊢
                exact hx.2
            _ ≤ (P k).natDegree := card_roots_le _ h0
            _ ≤ D := hD k (mem_range.1 hk)
    _ = K * D := by simp

end Roots

end DeltaLean
