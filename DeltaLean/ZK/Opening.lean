import DeltaLean.Properties
import DeltaLean.ZK.Blinding

/-!
# Zero knowledge, part 3: the opening of `r`

With hidden columns, the fork opens `r` instead of the quotient `h` (`vanishing/prover.rs`,
`Evaluated::linearize`, then `add_property` once per property):

  `r = ∑_j c_j f_j + K − (x^n − 1) h̃ + ∑_k w_k (∑_j λ_{k,j} f_j − Z_k q_k)`,

where `h̃ = ∑_t x^{tn} h_t` combines the quotient's pieces at `x` (`hCombined`),
`K = (x^n − 1) h̃(x) − ∑_j c_j f_j(x)`, and property `k` has weight `w_k = γ_p^{k+1}`,
coefficients `λ_{k,j}`, the value `Z_k = Z_{S_k}(x)` and the quotient `q_k` (`honestR`). The
verifier builds `[r]` from public data and asks for the value `0` at `x`.

* `honestR_eval_x`: `r(x) = ∑_k w_k (∑_j λ_{k,j} f_j(x) − Z_k q_k(x))`. Without properties,
  `r(x) = 0` for every program, witness and quotient `h` (`honestR_eval_x_eq_zero_of_noProps`).
  With properties, `r(x) = 0` as soon as every `q_k` is the quotient of `∑_j λ_{k,j} f_j` by
  `Z_{S_k}` (`honestR_eval_x_of_quotients`), which is the only quotient the honest prover
  computes: it aborts when a property fails. So the claimed value `0` is public.
* `r` also enters the multiopen argument, which reveals `q_S(x₃) = ∑_k x₁^k p_k(x₃)` for each
  point set `S`. For `r`'s set `{x}` this contains `r(x₃)`, which depends on the program. The
  same set contains `random_poly` (the last query, so with coefficient `1`), whose `n`
  coefficients are uniform and of which the proof reveals only `random_eval = rp(x)`.
  `card_masking`: for `x ≠ x₃` and `n ≥ 2`, the pair `(rp(x), c + κ rp(x₃))` is uniform on `F²`
  for every `c` and every `κ ≠ 0`, so it has the same distribution whatever `c` is (`masking`).
  `exists_rp` is the form the program-hiding proof uses.

`random_poly` with coefficients `a` is `finPoly a` (`DeltaLean/Counting.lean`).
-/

open Finset Polynomial

noncomputable section

namespace DeltaLean
namespace ZK

variable {F : Type*} [Field F]

section HonestR

variable {m K nh : ℕ}

/-- `h̃ = ∑_t x^{tn} h_t`: the pieces of the quotient combined with the scalars `x^{tn}`
(`Constructed::evaluate`; the verifier forms `∑_t x^{tn} [h_t]`). -/
def hCombined (x : F) (n : ℕ) (h : Fin nh → F[X]) : F[X] :=
  ∑ t : Fin nh, C (x ^ (n * (t : ℕ))) * h t

/-- The fork's `r`: `Evaluated::linearize` with the folded coefficients `c`, the hidden columns
`f` and the combined quotient `h`, then `add_property` for each property `k`, with weight `w k`,
coefficients `lam k`, `Z_{S_k}(x) = z k` and quotient `q k`. -/
def honestR (x : F) (n : ℕ) (c : Fin m → F) (f : Fin m → F[X]) (h : F[X]) (w : Fin K → F)
    (lam : Fin K → Fin m → F) (z : Fin K → F) (q : Fin K → F[X]) : F[X] :=
  (∑ j, C (c j) * f j + C ((x ^ n - 1) * h.eval x - ∑ j, c j * (f j).eval x) -
      C (x ^ n - 1) * h) +
    ∑ k, C (w k) * (∑ j, C (lam k j) * f j - C (z k) * q k)

/-- `r(x)` is the properties' part only: the linearized part vanishes at `x` by construction. -/
theorem honestR_eval_x (x : F) (n : ℕ) (c : Fin m → F) (f : Fin m → F[X]) (h : F[X])
    (w : Fin K → F) (lam : Fin K → Fin m → F) (z : Fin K → F) (q : Fin K → F[X]) :
    (honestR x n c f h w lam z q).eval x =
      ∑ k, w k * (∑ j, lam k j * (f j).eval x - z k * (q k).eval x) := by
  simp only [honestR, eval_add, eval_sub, eval_finsetSum, eval_mul, eval_C]
  ring

/-- **`r(x) = 0` without properties**, for every program `f`, every witness (which enters
through `c`) and every quotient `h`. -/
theorem honestR_eval_x_eq_zero_of_noProps (x : F) (n : ℕ) (c : Fin m → F) (f : Fin m → F[X])
    (h : F[X]) (w : Fin 0 → F) (lam : Fin 0 → Fin m → F) (z : Fin 0 → F) (q : Fin 0 → F[X]) :
    (honestR x n c f h w lam z q).eval x = 0 := by
  rw [honestR_eval_x]
  simp

/-- `r(x) = 0` when every property's quotient is right at `x`. -/
theorem honestR_eval_x_eq_zero (x : F) (n : ℕ) (c : Fin m → F) (f : Fin m → F[X]) (h : F[X])
    (w : Fin K → F) (lam : Fin K → Fin m → F) (z : Fin K → F) (q : Fin K → F[X])
    (hq : ∀ k, ∑ j, lam k j * (f j).eval x = z k * (q k).eval x) :
    (honestR x n c f h w lam z q).eval x = 0 := by
  rw [honestR_eval_x]
  exact Finset.sum_eq_zero fun k _ => by rw [hq k, sub_self, mul_zero]

/-- **`r(x) = 0` with properties**, for the honest quotients: if `∑_j λ_{k,j} f_j = Z_{S_k} q_k`
for every property `k` (what `divide_by_vanishing` computes when the property holds) and
`z k = Z_{S_k}(x)` (`vanishing_on`), then `r(x) = 0`, for every program, witness and `h`. -/
theorem honestR_eval_x_of_quotients (x : F) (n : ℕ) (c : Fin m → F) (f : Fin m → F[X])
    (h : F[X]) (w : Fin K → F) (lam : Fin K → Fin m → F) (z : Fin K → F) (q : Fin K → F[X])
    (ω : F) (rows : Fin K → Finset ℕ)
    (hq : ∀ k, ∑ j, C (lam k j) * f j = vanishingOn ω (rows k) * q k)
    (hz : ∀ k, z k = (vanishingOn ω (rows k)).eval x) :
    (honestR x n c f h w lam z q).eval x = 0 := by
  apply honestR_eval_x_eq_zero
  intro k
  have := congrArg (eval x) (hq k)
  simp only [eval_finsetSum, eval_mul, eval_C] at this
  rw [this, hz k]

end HonestR

section Masking

variable {n : ℕ}

theorem finPoly_add (a b : Fin n → F) : finPoly (a + b) = finPoly a + finPoly b := by
  simp only [finPoly, Pi.add_apply, C_add, add_mul, sum_add_distrib]

theorem finPoly_smul (c : F) (a : Fin n → F) : finPoly (c • a) = C c * finPoly a := by
  simp only [finPoly, Pi.smul_apply, smul_eq_mul, C_mul, mul_sum, mul_assoc]

theorem finPoly_single (j : Fin n) (c : F) : finPoly (Pi.single j c) = C c * X ^ (j : ℕ) := by
  classical
  unfold finPoly
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (mem_univ j) h

/-- The values of `random_poly` at `x` and `x₃`, as a linear map of its coefficients. -/
def rpEval (x x₃ : F) : (Fin n → F) →ₗ[F] F × F where
  toFun a := ((finPoly a).eval x, (finPoly a).eval x₃)
  map_add' a b := by simp only [finPoly_add, eval_add, Prod.mk_add_mk]
  map_smul' c a := by
    simp only [finPoly_smul, eval_mul, eval_C, RingHom.id_apply, Prod.smul_mk, smul_eq_mul]

/-- With at least two coefficients, `random_poly` takes any two values at two distinct
points. -/
theorem exists_rp {x x₃ : F} (hx : x ≠ x₃) (hn : 2 ≤ n) (v₁ v₂ : F) :
    ∃ a : Fin n → F, (finPoly a).eval x = v₁ ∧ (finPoly a).eval x₃ = v₂ := by
  classical
  have hx' : x₃ - x ≠ 0 := sub_ne_zero.2 hx.symm
  refine ⟨Pi.single ⟨0, by omega⟩ (v₁ - (v₂ - v₁) / (x₃ - x) * x) +
    Pi.single ⟨1, by omega⟩ ((v₂ - v₁) / (x₃ - x)), ?_, ?_⟩ <;>
    simp only [finPoly_add, finPoly_single, eval_add, eval_mul, eval_C, eval_X, pow_zero,
      pow_one, mul_one]
  · ring
  · field_simp
    ring

theorem rpEval_surjective {x x₃ : F} (hx : x ≠ x₃) (hn : 2 ≤ n) :
    Function.Surjective (rpEval (n := n) x x₃) := by
  intro v
  obtain ⟨a, h1, h2⟩ := exists_rp hx hn v.1 v.2
  exact ⟨a, Prod.ext h1 h2⟩

/-- **Masking, counting form.** For `x ≠ x₃`, `n ≥ 2` and `κ ≠ 0`, every pair `(v₁, v₂)` is
`(rp(x), c + κ rp(x₃))` for exactly `|F|^(n-2)` coefficient vectors of `random_poly`, whatever
`c` is: `random_eval` and the multiopen's value for `r`'s point set are jointly uniform. -/
theorem card_masking [Fintype F] [DecidableEq F] {x x₃ : F} (hx : x ≠ x₃) (hn : 2 ≤ n) {κ : F}
    (hκ : κ ≠ 0) (c v₁ v₂ : F) :
    (univ.filter fun a : Fin n → F =>
        (finPoly a).eval x = v₁ ∧ c + κ * (finPoly a).eval x₃ = v₂).card =
      Fintype.card F ^ (n - 2) := by
  classical
  have hfilter : (univ.filter fun a : Fin n → F =>
        (finPoly a).eval x = v₁ ∧ c + κ * (finPoly a).eval x₃ = v₂) =
      univ.filter fun a => rpEval x x₃ a = (v₁, (v₂ - c) / κ) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, rpEval, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk.injEq]
    refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
    · rw [eq_div_iff hκ]
      linear_combination h
    · rw [h]
      field_simp
      ring
  rw [hfilter, card_fiber_of_surjective _ (rpEval_surjective hx hn),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_prod,
    Module.finrank_self]

/-- **Masking.** The pair `(rp(x), c + κ rp(x₃))` has the same distribution for every `c`. -/
theorem masking [Fintype F] [DecidableEq F] {x x₃ : F} (hx : x ≠ x₃) (hn : 2 ≤ n) {κ : F}
    (hκ : κ ≠ 0) (c c' v₁ v₂ : F) :
    (univ.filter fun a : Fin n → F =>
        (finPoly a).eval x = v₁ ∧ c + κ * (finPoly a).eval x₃ = v₂).card =
      (univ.filter fun a : Fin n → F =>
        (finPoly a).eval x = v₁ ∧ c' + κ * (finPoly a).eval x₃ = v₂).card := by
  rw [card_masking hx hn hκ, card_masking hx hn hκ]

end Masking

end ZK
end DeltaLean
