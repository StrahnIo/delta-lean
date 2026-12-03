import Mathlib

/-!
# Zero knowledge, part 2: the hiding of Δ (and of every commitment)

The fork commits to each hidden column `f_j` as `Δ_j = Com(f_j; b_j)` with a fresh uniform blind
`b_j` (`plonk/prover.rs`, the `hidden_blinds`; a caller that supplies them must draw them fresh
and uniform), and every other commitment of the proof also gets a fresh uniform blind. The
commitment is Pedersen's vector commitment of the IPA,

  `Com(p; b) = ∑_i p_i g_i + b W`   (`pedersen`),

over a group `G` of prime order, modeled as an `F`-module in which `b ↦ b W` is a bijection
(`W` generates `G`). The generators `g_i` are arbitrary.

* `existsUnique_blind`: every group element is the commitment to `p` for exactly one blind, so
  `Com(p; b)` is uniform on `G` for a uniform `b`, whatever `p` is (`card_blind`);
* `card_blinds`, `delta_hiding`: the same for a vector of commitments with independent blinds;
  in particular Δ is uniform on `G^m` for every program;
* `pedersen_shift`: the form the program-hiding proof uses. Replacing `p` by `p'`, one fixed
  shift of the blind keeps the commitment.
-/

open Finset Polynomial

noncomputable section

namespace DeltaLean
namespace ZK

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G]

/-- The Pedersen (IPA) commitment `∑_i p_i g_i + b W`. -/
def pedersen (g : ℕ → G) (W : G) (p : F[X]) (b : F) : G :=
  (p.sum fun i a => a • g i) + b • W

theorem pedersen_add_blind (g : ℕ → G) (W : G) (p : F[X]) (b δ : F) :
    pedersen g W p (b + δ) = pedersen g W p b + δ • W := by
  simp only [pedersen, add_smul]
  abel

/-- **Every group element has exactly one blind.** -/
theorem existsUnique_blind {W : G} (hW : Function.Bijective fun b : F => b • W) (g : ℕ → G)
    (p : F[X]) (C : G) : ∃! b : F, pedersen g W p b = C := by
  obtain ⟨b, hb⟩ := hW.2 (C - p.sum fun i a => a • g i)
  simp only at hb
  refine ⟨b, ?_, fun b' hb' => hW.1 ?_⟩
  · simp only [pedersen, hb, add_sub_cancel]
  · simp only [pedersen] at hb'
    simp only [hb, ← hb', add_sub_cancel_left]

/-- For a fixed polynomial, the commitment is a bijection from blinds to group elements. -/
def pedersenEquiv {W : G} (hW : Function.Bijective fun b : F => b • W) (g : ℕ → G) (p : F[X]) :
    F ≃ G :=
  Equiv.ofBijective (pedersen g W p) <|
    (Function.bijective_iff_existsUnique _).2 fun C => existsUnique_blind hW g p C

/-- **Δ is uniform.** For a uniform blind, every group element is the commitment with
probability `1/|F|`, whatever the committed polynomial. -/
theorem card_blind [Fintype F] [DecidableEq G] {W : G}
    (hW : Function.Bijective fun b : F => b • W) (g : ℕ → G) (p : F[X]) (C : G) :
    (univ.filter fun b : F => pedersen g W p b = C).card = 1 := by
  obtain ⟨b, hb, hu⟩ := existsUnique_blind hW g p C
  rw [Finset.card_eq_one]
  refine ⟨b, ?_⟩
  ext b'
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun h => hu b' h, fun h => h ▸ hb⟩

/-- **A vector of commitments with independent blinds is uniform.** For every vector of
polynomials, each vector of group elements is reached by exactly one vector of blinds. -/
theorem card_blinds {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq G] {W : G}
    (hW : Function.Bijective fun b : F => b • W) (g : ℕ → G) (p : ι → F[X]) (C : ι → G) :
    (univ.filter fun b : ι → F => ∀ i, pedersen g W (p i) (b i) = C i).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  refine ⟨fun i => (pedersenEquiv hW g (p i)).symm (C i), ?_⟩
  ext b
  simp only [mem_filter, mem_univ, true_and, mem_singleton, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Equiv.eq_symm_apply]
  rfl

/-- **Δ hides the program.** The commitments to two programs `f` and `f'` (one polynomial per
hidden column), with independent uniform blinds, have the same distribution. -/
theorem delta_hiding {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype F] [DecidableEq G]
    {W : G}
    (hW : Function.Bijective fun b : F => b • W) (g : ℕ → G) (f f' : ι → F[X]) (C : ι → G) :
    (univ.filter fun b : ι → F => ∀ i, pedersen g W (f i) (b i) = C i).card =
      (univ.filter fun b : ι → F => ∀ i, pedersen g W (f' i) (b i) = C i).card := by
  rw [card_blinds hW g f C, card_blinds hW g f' C]

/-- **The shift.** Replacing the committed polynomial `p` by `p'`, adding one fixed `δ` to the
blind keeps the commitment. -/
theorem pedersen_shift {W : G} (hW : Function.Bijective fun b : F => b • W) (g : ℕ → G)
    (p p' : F[X]) : ∃ δ : F, ∀ b, pedersen g W p' (b + δ) = pedersen g W p b := by
  obtain ⟨δ, hδ⟩ := hW.2 ((p.sum fun i a => a • g i) - p'.sum fun i a => a • g i)
  simp only at hδ
  refine ⟨δ, fun b => ?_⟩
  rw [pedersen_add_blind, hδ]
  simp only [pedersen]
  abel

end ZK
end DeltaLean
