import DeltaLean.Counting

/-!
# The set gate and the Schnorr gate (Theorem "Set gate", (G1))

Commitments are Pedersen vector commitments `Com(v; b) = ∑_t v_t g_t + b W` in a module `G` over
`F` (the curve group over its scalar field). The prover's Δ commits to the program's columns
`f_j` with blinds `b_j`; member `i` of the approved set commits to `φ^{(i)}_j` with blinds
`ρ^{(i)}_j`. With `α` drawn after Δ and the set, the verifier forms
`D_i = ∑_j α^j (Δ_j - C*^{(i)}_j)`, and the one-out-of-many proof shows that some `D_i` is a
known multiple `ε W` of `W`. The Schnorr gate is the case of one member.

* `gateD_com`: `D_i` commits to `∑_j α^j (f_j - φ^{(i)}_j)`, by linearity;
* `setGate_sound`: if `D_i = ε W`, then `f = φ^{(i)}`, or that combination is zero, or the
  prover's values give an explicit nontrivial relation `∑_t v_t g_t = s W` (in the algebraic group
  model, a discrete-logarithm break);
* `setGate_bad_card`: the combination is zero for some member with a different program for at
  most `N (m - 1)` values of `α`, the paper's `N m / |F|`;
* `setGate_soundness`: together, outside at most `N (m - 1)` values of `α`, an accepted set gate
  for member `i` means Δ holds member `i`'s program, unless the prover knows a relation among
  the generators.
-/

open Finset

noncomputable section

namespace DeltaLean

variable {F : Type*} [Field F] {G : Type*} [AddCommGroup G] [Module F G] {n m N : ℕ}

/-- The Pedersen vector commitment `∑_t v_t g_t + b W`. -/
def com (g : Fin n → G) (w : G) (v : Fin n → F) (b : F) : G := ∑ t, v t • g t + b • w

/-- `D = ∑_j α^j (Δ_j - C*_j)`. -/
def gateD (α : F) (Δ C : Fin m → G) : G := ∑ j : Fin m, α ^ (j : ℕ) • (Δ j - C j)

/-- `D_i` is the commitment to `∑_j α^j (f_j - φ_j)` with blind `∑_j α^j (b_j - ρ_j)`. -/
theorem gateD_com (g : Fin n → G) (w : G) (α : F) (f φ : Fin m → Fin n → F) (b ρ : Fin m → F) :
    gateD α (fun j => com g w (f j) (b j)) (fun j => com g w (φ j) (ρ j)) =
      com g w (fun t => ∑ j : Fin m, α ^ (j : ℕ) * (f j t - φ j t)) (∑ j : Fin m, α ^ (j : ℕ) * (b j - ρ j)) := by
  have h1 : ∀ j, com g w (f j) (b j) - com g w (φ j) (ρ j) =
      ∑ t, (f j t - φ j t) • g t + (b j - ρ j) • w := by
    intro j
    simp only [com, sub_smul, sum_sub_distrib]
    abel
  simp only [gateD, h1]
  simp only [smul_add, smul_sum, smul_smul, com, sum_smul, sum_add_distrib]
  rw [sum_comm]

/-- **Set gate, one member.** If `D_i = ε W`, then Δ holds member `i`'s program, or `α` makes
`∑_j α^j (f_j - φ^{(i)}_j)` vanish, or `v = ∑_j α^j (f_j - φ^{(i)}_j) ≠ 0` satisfies
`∑_t v_t g_t = (ε - ∑_j α^j (b_j - ρ_j)) W`, a nontrivial relation among the generators. -/
theorem setGate_sound (g : Fin n → G) (w : G) (f : Fin m → Fin n → F) (b : Fin m → F)
    (φ : Fin N → Fin m → Fin n → F) (ρ : Fin N → Fin m → F) (α ε : F) (i : Fin N)
    (hacc : gateD α (fun j => com g w (f j) (b j)) (fun j => com g w (φ i j) (ρ i j)) = ε • w) :
    f = φ i ∨ (∀ t, ∑ j : Fin m, α ^ (j : ℕ) * (f j t - φ i j t) = 0) ∨
      ∃ v : Fin n → F, v ≠ 0 ∧
        ∑ t, v t • g t = (ε - ∑ j : Fin m, α ^ (j : ℕ) * (b j - ρ i j)) • w := by
  by_cases hf : f = φ i
  · exact Or.inl hf
  · right
    by_cases hv : ∀ t, ∑ j : Fin m, α ^ (j : ℕ) * (f j t - φ i j t) = 0
    · exact Or.inl hv
    · right
      refine ⟨fun t => ∑ j : Fin m, α ^ (j : ℕ) * (f j t - φ i j t),
        fun h0 => hv fun t => congrFun h0 t, ?_⟩
      rw [gateD_com, com] at hacc
      rw [sub_smul, ← hacc]
      abel

/-- At most `N (m - 1)` values of `α` make the combination vanish for a member whose program
differs from Δ's. -/
theorem setGate_bad_card [Fintype F] [DecidableEq F] (f : Fin m → Fin n → F)
    (φ : Fin N → Fin m → Fin n → F) :
    (univ.filter fun α : F => ∃ i, f ≠ φ i ∧ ∀ t, ∑ j : Fin m, α ^ (j : ℕ) * (f j t - φ i j t) = 0).card ≤
      N * (m - 1) := by
  calc (univ.filter fun α : F => ∃ i, f ≠ φ i ∧
          ∀ t, ∑ j : Fin m, α ^ (j : ℕ) * (f j t - φ i j t) = 0).card
      ≤ (univ.biUnion fun i : Fin N => univ.filter fun α : F =>
          f ≠ φ i ∧ ∀ t, ∑ j : Fin m, α ^ (j : ℕ) * (f j t - φ i j t) = 0).card := by
        apply card_le_card
        intro α hα
        simp only [mem_filter, mem_univ, true_and] at hα
        obtain ⟨i, hi⟩ := hα
        simp only [mem_biUnion, mem_univ, mem_filter, true_and]
        exact ⟨i, hi⟩
    _ ≤ ∑ i : Fin N, (univ.filter fun α : F =>
          f ≠ φ i ∧ ∀ t, ∑ j : Fin m, α ^ (j : ℕ) * (f j t - φ i j t) = 0).card := card_biUnion_le
    _ ≤ ∑ _i : Fin N, (m - 1) := by
        apply sum_le_sum
        intro i _
        by_cases hfi : f = φ i
        · simp [hfi]
        · have hex : ∃ j t, f j t ≠ φ i j t := by
            by_contra hcon
            push Not at hcon
            exact hfi (funext fun j => funext fun t => hcon j t)
          obtain ⟨j0, t0, hne⟩ := hex
          calc (univ.filter fun α : F =>
                  f ≠ φ i ∧ ∀ t, ∑ j : Fin m, α ^ (j : ℕ) * (f j t - φ i j t) = 0).card
              ≤ (univ.filter fun α : F => ∑ j : Fin m, (f j t0 - φ i j t0) * α ^ (j : ℕ) = 0).card := by
                apply card_le_card
                intro α hα
                simp only [mem_filter, mem_univ, true_and] at hα ⊢
                calc ∑ j : Fin m, (f j t0 - φ i j t0) * α ^ (j : ℕ)
                    = ∑ j : Fin m, α ^ (j : ℕ) * (f j t0 - φ i j t0) :=
                      sum_congr rfl fun j _ => mul_comm _ _
                  _ = 0 := hα.2 t0
            _ ≤ m - 1 := card_sum_pow_eq_zero_le (fun j => f j t0 - φ i j t0)
                ⟨j0, sub_ne_zero.2 hne⟩
    _ = N * (m - 1) := by simp

/-- **Theorem (Set gate), soundness.** There is a set of at most `N (m - 1)` values of `α` such
that for every other `α`: if the one-out-of-many proof certifies `D_i = ε W` for a member `i`,
then Δ holds member `i`'s program, or the prover's values are a nontrivial relation
`∑_t v_t g_t = s W` among the generators. With one member this is (G1) for the Schnorr gate. -/
theorem setGate_soundness [Fintype F] [DecidableEq F] (g : Fin n → G) (w : G)
    (f : Fin m → Fin n → F) (b : Fin m → F) (φ : Fin N → Fin m → Fin n → F)
    (ρ : Fin N → Fin m → F) :
    ∃ Bad : Finset F, Bad.card ≤ N * (m - 1) ∧ ∀ α ∉ Bad, ∀ (i : Fin N) (ε : F),
      gateD α (fun j => com g w (f j) (b j)) (fun j => com g w (φ i j) (ρ i j)) = ε • w →
        f = φ i ∨ ∃ v : Fin n → F, v ≠ 0 ∧ ∃ s : F, ∑ t, v t • g t = s • w := by
  refine ⟨univ.filter fun α : F => ∃ i, f ≠ φ i ∧
    ∀ t, ∑ j : Fin m, α ^ (j : ℕ) * (f j t - φ i j t) = 0, setGate_bad_card f φ, ?_⟩
  intro α hα i ε hacc
  rcases setGate_sound g w f b φ ρ α ε i hacc with h | h | ⟨v, hv, hrel⟩
  · exact Or.inl h
  · by_cases hfi : f = φ i
    · exact Or.inl hfi
    · exact absurd (by simp only [mem_filter, mem_univ, true_and]; exact ⟨i, hfi, h⟩) hα
  · exact Or.inr ⟨v, hv, _, hrel⟩

end DeltaLean
