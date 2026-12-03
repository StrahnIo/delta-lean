import DeltaLean.Halo2.Permutation
import DeltaLean.Properties

/-!
# halo2's PIOP is knowledge-sound, and so is the fork's

`halo2_knowledgeSound` proves the hypothesis that `fork_knowledgeSound` and
`props_knowledgeSound` take, for an explicit relation and error:

* `Halo2Rel`: for the round-1 polynomials (advice and hidden, with the fixed and instance
  polynomials), every gate vanishes on every row of the domain, the copy constraints of the cell
  permutation `σ` hold on the usable rows, and every lookup's input tuple on a usable row is one
  of its table tuples on the usable rows;
* `halo2Error = vanishingError + lookupError + permError`, the vanishing argument's error counted
  once.

The hypotheses are about the verifying key (`Index.Degrees`, `Index.Rows`, `Index.Copies`) and
the constraint system (`CS.WF`). `fork_knowledgeSound_halo2` composes the result with
`fork_knowledgeSound`: the fork's PIOP is knowledge-sound for `Halo2Rel` with no assumption about
halo2. `props_knowledgeSound_halo2` does the same for Theorem (Property arguments).
-/

open Finset Polynomial

noncomputable section

namespace DeltaLean

variable {F : Type*} [Field F] {m : ℕ}

/-- The usable rows, `n + lastRot` (halo2's `lastRot = -(blinding + 1)`). -/
def usableRows (cs : CS F m) (I : Index F) : ℕ := ((I.n : ℤ) + cs.lastRot).toNat

/-- halo2's requirements on the constraint system: gates read round-1 columns only, and every
lookup is well formed (`Lookup.WF`). -/
def CS.WF (cs : CS F m) : Prop := (∀ g ∈ cs.gates, g.round1 = true) ∧ ∀ l ∈ cs.lookups, l.WF

/-- **halo2's relation** on the round-1 polynomials: the gates, the copy constraints of `σ` and
the lookups hold. -/
def Halo2Rel (cs : CS F m) (I : Index F) (inst : ℕ → F[X])
    (σ : Equiv.Perm (PermCell cs (usableRows cs I))) (hidden : Fin m → F[X])
    (advice : ℕ → F[X]) : Prop :=
  GatesHold cs I inst hidden advice ∧ CopiesHold cs I inst (usableRows cs I) σ hidden advice ∧
    LookupsHold cs I inst (usableRows cs I) hidden advice

/-- halo2's knowledge error: `(N - 1 + D_E) / |F| + (u (K - 1) + 4u) / |F| + 3 W u / |F|`. -/
def halo2Error [Fintype F] (cs : CS F m) (I : Index F) : ℝ :=
  vanishingError cs I + lookupError cs (usableRows cs I) + permError cs (usableRows cs I)

/-- **halo2's PIOP is knowledge-sound.** For a well-formed constraint system and verifying key,
halo2's verifier (with the hidden columns as first-round advice) is knowledge-sound for
`Halo2Rel` with error `halo2Error`, against provers whose polynomials have the degrees the
commitments allow. -/
theorem halo2_knowledgeSound [Fintype F] (cs : CS F m) (hcs : cs.WF) (I : Index F)
    (inst : ℕ → F[X]) (σ : Equiv.Perm (PermCell cs (usableRows cs I))) (hD : I.Degrees)
    (hR : I.Rows (usableRows cs I)) (hC : I.Copies cs (usableRows cs I) σ)
    (hinst : ∀ c, (inst c).natDegree < I.n) :
    KnowledgeSound (acceptH2 cs I inst) (fun P => Halo2Rel cs I inst σ P.hidden P.advice)
      (fun P => P.Bounded I.n I.d) (halo2Error cs I) := by
  classical
  intro P hP
  calc _ ≤ ((((univ.filter fun c : Chal F => acceptH2 cs I inst P c ∧
          ¬ ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c)) ∪
        univ.filter fun c : Chal F =>
          ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) ∧
            ¬ LookupsHold cs I inst (usableRows cs I) P.hidden P.advice) ∪
        univ.filter fun c : Chal F =>
          ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) ∧
            ¬ CopiesHold cs I inst (usableRows cs I) σ P.hidden P.advice).card : ℝ) := by
        refine Nat.cast_le.2 (card_le_card ?_)
        intro c hc
        simp only [mem_filter, mem_univ, true_and] at hc
        simp only [mem_union, mem_filter, mem_univ, true_and]
        by_cases hv : ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c)
        · -- the constraints vanish, so the gates hold: a lookup or a copy constraint fails
          have hg := gatesHold_of_vanish cs I inst P hcs.1 _ _ _ hv
          by_cases hl : LookupsHold cs I inst (usableRows cs I) P.hidden P.advice
          · exact Or.inr ⟨hv, fun hcp => hc.2 ⟨hg, hcp, hl⟩⟩
          · exact Or.inl (Or.inr ⟨hv, hl⟩)
        · exact Or.inl (Or.inl ⟨hc.1, hv⟩)
    _ ≤ ((univ.filter fun c : Chal F => acceptH2 cs I inst P c ∧
          ¬ ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c)).card : ℝ) +
        ((univ.filter fun c : Chal F =>
          ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) ∧
            ¬ LookupsHold cs I inst (usableRows cs I) P.hidden P.advice).card : ℝ) +
        ((univ.filter fun c : Chal F =>
          ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) ∧
            ¬ CopiesHold cs I inst (usableRows cs I) σ P.hidden P.advice).card : ℝ) := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ vanishingError cs I * Fintype.card (Chal F) +
          lookupError cs (usableRows cs I) * Fintype.card (Chal F) +
          permError cs (usableRows cs I) * Fintype.card (Chal F) :=
        add_le_add (add_le_add (vanishing_sound cs I inst hD hinst P hP)
          (lookups_sound cs I inst _ hR hD.omega_pow hcs.2 P))
          (copies_sound cs I inst _ σ hR hC P)
    _ = halo2Error cs I * Fintype.card (Chal F) := by
        rw [halo2Error]
        ring

/-- **The fork's PIOP is knowledge-sound, with no assumption about halo2.** For a constraint
system passing (K1)–(K3) and halo2's well-formedness conditions, and a well-formed verifying key,
the fork's verifier is knowledge-sound for `Halo2Rel` with error `halo2Error`. -/
theorem fork_knowledgeSound_halo2 [Fintype F] (cs : CS F m) (h1 : K1 cs) (h2 : K2 cs)
    (h3 : K3 cs) (hcs : cs.WF) (I : Index F) (inst : ℕ → F[X])
    (σ : Equiv.Perm (PermCell cs (usableRows cs I))) (hD : I.Degrees)
    (hR : I.Rows (usableRows cs I)) (hC : I.Copies cs (usableRows cs I) σ)
    (hinst : ∀ c, (inst c).natDegree < I.n) :
    KnowledgeSound (acceptFork cs I inst) (fun P => Halo2Rel cs I inst σ P.hidden P.advice)
      (fun P => P.Bounded I.n I.d) (halo2Error cs I) :=
  fork_knowledgeSound cs h1 h2 h3 I inst (Halo2Rel cs I inst σ) (halo2Error cs I)
    (halo2_knowledgeSound cs hcs I inst σ hD hR hC hinst)

open Classical in
/-- **Theorem (Property arguments), with no assumption about halo2.** The challenges on which the
fork with `K` properties accepts although `Halo2Rel` or some property fails are at most a
`halo2Error + (K + K D) / |F|` fraction. -/
theorem props_knowledgeSound_halo2 [Fintype F] [DecidableEq F] (cs : CS F m) (h1 : K1 cs)
    (h2 : K2 cs) (h3 : K3 cs) (hcs : cs.WF) (I : Index F) (inst : ℕ → F[X])
    (σ : Equiv.Perm (PermCell cs (usableRows cs I))) (hDeg : I.Degrees)
    (hR : I.Rows (usableRows cs I)) (hC : I.Copies cs (usableRows cs I) σ)
    (hinst : ∀ c, (inst c).natDegree < I.n) (K D : ℕ) (props : ℕ → Property F m)
    (P : PProver F m) (hP : ∀ βp, (P.toProver βp).Bounded I.n I.d)
    (hD : ∀ βp, ∀ k < K, ((props k).poly I.omega P.hidden βp (P.quot βp k)).natDegree ≤ D) :
    ((univ.filter fun ω : PChal F => acceptProps cs I inst K props P ω ∧
        ¬ (Halo2Rel cs I inst σ P.hidden (P.rest ω.1.1).advice ∧
          ∀ k < K, (props k).Holds I.omega P.hidden ω.1.1)).card : ℝ) ≤
      halo2Error cs I * Fintype.card (PChal F) + (K + K * D) * Fintype.card (F × Chal F) :=
  props_knowledgeSound cs h1 h2 h3 I inst (Halo2Rel cs I inst σ) (halo2Error cs I)
    (halo2_knowledgeSound cs hcs I inst σ hDeg hR hC hinst) K D props P hP hD

end DeltaLean
