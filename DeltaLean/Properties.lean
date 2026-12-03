import DeltaLean.Relative
import DeltaLean.Counting

/-!
# Property arguments (Theorem "Property arguments")

A property says that `L = ∑_j λ_j f_j - T` vanishes on a public row set `S`, for the hidden
columns `f_j`. The fork (`plonk::verifier`, `plonk::hidden::HiddenProperty`) runs it like this:

* after Δ, the property statements are hashed and a challenge `β_p` is drawn (the `Random`
  coefficients are `λ_j = β_p^j`); then the prover commits to one quotient `Q_k` per property,
  before the instance, the advice and every other challenge;
* after `x` and every evaluation, a challenge `γ_p` is drawn, and `[r]` gets the extra terms
  `∑_k γ_p^{k+1} (∑_j λ_{k,j} Δ_j - [T_k] - Z_{S_k}(x) [Q_k])`; the check is still one opening of
  `[r]` at `x` to 0.

So the verifier accepts iff the fold is linear and
`r(x) + ∑_k γ_p^{k+1} P_k(x) = 0`, where `P_k = L_k - Z_{S_k} Q_k` (`acceptProps`).

`props_knowledgeSound` bounds the probability that it accepts while either the circuit's relation
fails or some property fails, by halo2's `ε` plus `(K + K D) / |F|` (`K` properties, `D` a
degree bound for the `P_k`). The two new terms are the two Schwartz–Zippel steps of the paper's
proof: `γ_p` drawn after every evaluation (so `r(x) = 0` and every `P_k(x) = 0` separately), and
`x` drawn after every `Q_k` (so `P_k = 0`, i.e. `Z_{S_k}` divides `L_k`).

`random_combination` adds the step for `Random` coefficients: if some hidden column doesn't
vanish on `S`, the random combination `∑_j β^j f_j` does for at most `m - 1` values of `β`.
-/

open Finset Polynomial

noncomputable section

namespace DeltaLean

variable {F : Type*} [Field F] {m : ℕ}

/-- A linear property of the hidden columns: `∑_j λ_j f_j - T` vanishes on the rows `rows`. The
coefficients may depend on the property challenge `β_p` (the fork's `Random` coefficients are
`λ_j = β_p^j`); the fork's three properties have template `T = 0`. -/
structure Property (F : Type*) [Field F] (m : ℕ) where
  coeff : F → Fin m → F
  template : F[X]
  rows : Finset ℕ

/-- `Z_S = ∏_{s ∈ S} (X - ω^s)`. -/
def vanishingOn (ω : F) (S : Finset ℕ) : F[X] := ∏ s ∈ S, (X - C (ω ^ s))

namespace Property

variable (pr : Property F m)

/-- `L = ∑_j λ_j f_j - T`. -/
def comb (f : Fin m → F[X]) (βp : F) : F[X] := ∑ j, C (pr.coeff βp j) * f j - pr.template

/-- `P = L - Z_S Q`, whose value at `x` the property adds to `r(x)`. -/
def poly (ω : F) (f : Fin m → F[X]) (βp : F) (q : F[X]) : F[X] :=
  pr.comb f βp - vanishingOn ω pr.rows * q

/-- The property holds: `L` vanishes on `S`. -/
def Holds (ω : F) (f : Fin m → F[X]) (βp : F) : Prop :=
  ∀ s ∈ pr.rows, (pr.comb f βp).eval (ω ^ s) = 0

/-- If `P = 0` then `L = Z_S Q` vanishes on `S`. -/
theorem holds_of_poly_eq_zero (ω : F) (f : Fin m → F[X]) (βp : F) (q : F[X])
    (h : pr.poly ω f βp q = 0) : pr.Holds ω f βp := by
  intro s hs
  have hL : pr.comb f βp = vanishingOn ω pr.rows * q := sub_eq_zero.1 h
  have hZ : (vanishingOn ω pr.rows).eval (ω ^ s) = 0 := by
    rw [vanishingOn, eval_prod]
    exact prod_eq_zero hs (by simp)
  rw [hL, eval_mul, hZ, zero_mul]

end Property

/-- A prover for a package with properties: Δ, then (after `β_p`) the quotients `Q_k`, then a
halo2 prover for the rest, whose messages may depend on `β_p`. -/
structure PProver (F : Type*) [Field F] (m : ℕ) where
  hidden : Fin m → F[X]
  quot : F → ℕ → F[X]
  rest : F → Prover F m

/-- The halo2 prover the package prover runs once `β_p` is drawn (its hidden columns are Δ). -/
def PProver.toProver (P : PProver F m) (βp : F) : Prover F m :=
  { P.rest βp with hidden := P.hidden }

/-- The challenges: `((β_p, the halo2 challenges), γ_p)`. -/
abbrev PChal (F : Type*) := (F × Chal F) × F

/-- `P_k(x)`. -/
def propEval (I : Index F) (props : ℕ → Property F m) (P : PProver F m) (a : F × Chal F)
    (k : ℕ) : F :=
  ((props k).poly I.omega P.hidden a.1 (P.quot a.1 k)).eval (Chal.x a.2)

/-- The vanishing identity at `x` for the halo2 part. -/
def propsVV (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : PProver F m) (a : F × Chal F) :
    F :=
  vanishingValue cs I inst (P.toProver a.1) a.2

/-- The fork's verifier with `K` properties: a linear fold, and
`r(x) + ∑_{k<K} γ_p^{k+1} P_k(x) = 0`. -/
def acceptProps (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (K : ℕ)
    (props : ℕ → Property F m) (P : PProver F m) (ω : PChal F) : Prop :=
  (forkForm cs I inst (P.toProver ω.1.1) ω.1.2).nonlinear = false ∧
    rValue cs I inst (P.toProver ω.1.1) ω.1.2 +
        ∑ k ∈ range K, ω.2 ^ (k + 1) * propEval I props P ω.1 k = 0

open Classical in
/-- **Theorem (Property arguments), relative to halo2.** Assume halo2's PIOP with the hidden
columns as first-round advice is knowledge-sound with error `ε` for `rel`, and the constraint
system passes (K1)–(K3). Then, for a package prover with `K` properties whose polynomials
`P_k = L_k - Z_{S_k} Q_k` have degree at most `D`, the challenges on which the fork accepts
although `rel` fails or some property fails number at most
`ε |challenges| + (K + K D) |challenges| / |F|`. -/
theorem props_knowledgeSound [Fintype F] [DecidableEq F] (cs : CS F m) (h1 : K1 cs) (h2 : K2 cs)
    (h3 : K3 cs) (I : Index F) (inst : ℕ → F[X]) (rel : (Fin m → F[X]) → (ℕ → F[X]) → Prop)
    (ε : ℝ)
    (hH2 : KnowledgeSound (acceptH2 cs I inst) (fun P => rel P.hidden P.advice)
      (fun P => P.Bounded I.n I.d) ε)
    (K D : ℕ) (props : ℕ → Property F m) (P : PProver F m)
    (hP : ∀ βp, (P.toProver βp).Bounded I.n I.d)
    (hD : ∀ βp, ∀ k < K, ((props k).poly I.omega P.hidden βp (P.quot βp k)).natDegree ≤ D) :
    ((univ.filter fun ω : PChal F => acceptProps cs I inst K props P ω ∧
        ¬ (rel P.hidden (P.rest ω.1.1).advice ∧
          ∀ k < K, (props k).Holds I.omega P.hidden ω.1.1)).card : ℝ) ≤
      ε * Fintype.card (PChal F) + (K + K * D) * Fintype.card (F × Chal F) := by
  classical
  -- What the verifier checks: the vanishing identity plus the properties' terms.
  have hacc : ∀ ω : PChal F, acceptProps cs I inst K props P ω →
      propsVV cs I inst P ω.1 + ∑ k ∈ range K, ω.2 ^ (k + 1) * propEval I props P ω.1 k = 0 := by
    intro ω h
    obtain ⟨_, hr⟩ := rValue_eq cs h1 h2 h3 I inst (P.toProver ω.1.1) ω.1.2
    have h' := h.2
    rw [hr] at h'
    exact h'
  -- The bad challenges lie in three events.
  have hsub : (univ.filter fun ω : PChal F => acceptProps cs I inst K props P ω ∧
        ¬ (rel P.hidden (P.rest ω.1.1).advice ∧
          ∀ k < K, (props k).Holds I.omega P.hidden ω.1.1)) ⊆
      ((univ.filter fun ω : PChal F =>
          ¬ (propsVV cs I inst P ω.1 = 0 ∧ ∀ k < K, propEval I props P ω.1 k = 0) ∧
            propsVV cs I inst P ω.1 +
              ∑ k ∈ range K, ω.2 ^ (k + 1) * propEval I props P ω.1 k = 0) ∪
        univ.filter fun ω : PChal F => acceptH2 cs I inst (P.toProver ω.1.1) ω.1.2 ∧
          ¬ rel P.hidden (P.toProver ω.1.1).advice) ∪
      univ.filter fun ω : PChal F => ∃ k < K,
        (props k).poly I.omega P.hidden ω.1.1 (P.quot ω.1.1 k) ≠ 0 ∧
          ((props k).poly I.omega P.hidden ω.1.1 (P.quot ω.1.1 k)).eval (Chal.x ω.1.2) = 0 := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    obtain ⟨hA, hbad⟩ := hω
    have hsum := hacc ω hA
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases hz : propsVV cs I inst P ω.1 = 0 ∧ ∀ k < K, propEval I props P ω.1 k = 0
    · by_cases hrel : rel P.hidden (P.rest ω.1.1).advice
      · right
        have hnot : ¬ ∀ k < K, (props k).Holds I.omega P.hidden ω.1.1 := fun h => hbad ⟨hrel, h⟩
        push Not at hnot
        obtain ⟨k, hk, hk'⟩ := hnot
        exact ⟨k, hk, fun h0 => hk' ((props k).holds_of_poly_eq_zero I.omega P.hidden ω.1.1 _ h0),
          hz.2 k hk⟩
      · exact Or.inl (Or.inr ⟨hz.1, hrel⟩)
    · exact Or.inl (Or.inl ⟨hz, hsum⟩)
  -- γ_p: unless the vanishing identity and every P_k(x) are zero, at most K values.
  have hB1 : ((univ.filter fun ω : PChal F =>
      ¬ (propsVV cs I inst P ω.1 = 0 ∧ ∀ k < K, propEval I props P ω.1 k = 0) ∧
        propsVV cs I inst P ω.1 +
          ∑ k ∈ range K, ω.2 ^ (k + 1) * propEval I props P ω.1 k = 0).card : ℝ) ≤
      Fintype.card (F × Chal F) * K := by
    have hfib : ∀ a : F × Chal F, (univ.filter fun γp : F =>
        ¬ (propsVV cs I inst P a = 0 ∧ ∀ k < K, propEval I props P a k = 0) ∧
          propsVV cs I inst P a + ∑ k ∈ range K, γp ^ (k + 1) * propEval I props P a k = 0).card
        ≤ K := by
      intro a
      by_cases hq : propsVV cs I inst P a = 0 ∧ ∀ k < K, propEval I props P a k = 0
      · calc _ = 0 := by
              rw [card_eq_zero, filter_eq_empty_iff]
              intro b _ hb
              exact hb.1 hq
          _ ≤ K := Nat.zero_le _
      · calc _ ≤ (univ.filter fun γ : F => propsVV cs I inst P a +
                ∑ k ∈ range K, γ ^ (k + 1) * propEval I props P a k = 0).card := by
              apply card_le_card
              intro b hb
              simp only [mem_filter, mem_univ, true_and] at hb ⊢
              exact hb.2
          _ ≤ K := card_sum_pow_succ_eq_zero_le _ _ K hq
    exact_mod_cast card_filter_prod_le (fun ω : PChal F =>
      ¬ (propsVV cs I inst P ω.1 = 0 ∧ ∀ k < K, propEval I props P ω.1 k = 0) ∧
        propsVV cs I inst P ω.1 +
          ∑ k ∈ range K, ω.2 ^ (k + 1) * propEval I props P ω.1 k = 0) K hfib
  -- halo2's soundness, once per β_p.
  have hB2 : ((univ.filter fun ω : PChal F => acceptH2 cs I inst (P.toProver ω.1.1) ω.1.2 ∧
      ¬ rel P.hidden (P.toProver ω.1.1).advice).card : ℝ) ≤ ε * Fintype.card (PChal F) := by
    rw [card_filter_fst _ (fun a : F × Chal F => acceptH2 cs I inst (P.toProver a.1) a.2 ∧
      ¬ rel P.hidden (P.toProver a.1).advice) (fun a b => Iff.rfl)]
    have hfib : ∀ βp : F, ((univ.filter fun c : Chal F => acceptH2 cs I inst (P.toProver βp) c ∧
        ¬ rel P.hidden (P.toProver βp).advice).card : ℝ) ≤ ε * Fintype.card (Chal F) :=
      fun βp => hH2 (P.toProver βp) (hP βp)
    have hq := card_filter_prod_le_real (fun a : F × Chal F =>
      acceptH2 cs I inst (P.toProver a.1) a.2 ∧ ¬ rel P.hidden (P.toProver a.1).advice) _ hfib
    have hF : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
    rw [Fintype.card_prod (F × Chal F) F, Fintype.card_prod F (Chal F)]
    push_cast
    calc ((univ.filter fun a : F × Chal F => acceptH2 cs I inst (P.toProver a.1) a.2 ∧
            ¬ rel P.hidden (P.toProver a.1).advice).card : ℝ) * Fintype.card F
        ≤ Fintype.card F * (ε * Fintype.card (Chal F)) * Fintype.card F :=
          mul_le_mul_of_nonneg_right hq hF
      _ = ε * (Fintype.card F * Fintype.card (Chal F) * Fintype.card F) := by ring
  -- x: each nonzero P_k has at most D roots.
  have hB3 : (univ.filter fun ω : PChal F => ∃ k < K,
      (props k).poly I.omega P.hidden ω.1.1 (P.quot ω.1.1 k) ≠ 0 ∧
        ((props k).poly I.omega P.hidden ω.1.1 (P.quot ω.1.1 k)).eval (Chal.x ω.1.2) = 0).card ≤
      K * D * Fintype.card (F × Chal F) := by
    rw [card_filter_fst _ (fun a : F × Chal F => ∃ k < K,
      (props k).poly I.omega P.hidden a.1 (P.quot a.1 k) ≠ 0 ∧
        ((props k).poly I.omega P.hidden a.1 (P.quot a.1 k)).eval (Chal.x a.2) = 0)
      (fun a b => Iff.rfl)]
    have hfib : ∀ βp : F, (univ.filter fun c : Chal F => ∃ k < K,
        (props k).poly I.omega P.hidden βp (P.quot βp k) ≠ 0 ∧
          ((props k).poly I.omega P.hidden βp (P.quot βp k)).eval (Chal.x c) = 0).card ≤
        Fintype.card (((F × F) × F) × F) * (K * D) := by
      intro βp
      apply card_filter_prod_le _ (K * D)
      intro pre
      calc _ ≤ (univ.filter fun x : F => ∃ k < K,
              (props k).poly I.omega P.hidden βp (P.quot βp k) ≠ 0 ∧
                ((props k).poly I.omega P.hidden βp (P.quot βp k)).eval x = 0).card := by
            apply card_le_card
            intro x hx
            simp only [mem_filter, mem_univ, true_and] at hx ⊢
            exact hx
        _ ≤ K * D := card_exists_roots_le K D _ (fun k hk => hD βp k hk)
    have h3' := card_filter_prod_le (fun a : F × Chal F => ∃ k < K,
      (props k).poly I.omega P.hidden a.1 (P.quot a.1 k) ≠ 0 ∧
        ((props k).poly I.omega P.hidden a.1 (P.quot a.1 k)).eval (Chal.x a.2) = 0) _ hfib
    calc _ ≤ Fintype.card F * (Fintype.card (((F × F) × F) × F) * (K * D)) * Fintype.card F :=
          Nat.mul_le_mul_right _ h3'
      _ = K * D * Fintype.card (F × Chal F) := by
          rw [Fintype.card_prod F (Chal F), Fintype.card_prod (((F × F) × F) × F) F]
          ring
  have hB3' : ((univ.filter fun ω : PChal F => ∃ k < K,
      (props k).poly I.omega P.hidden ω.1.1 (P.quot ω.1.1 k) ≠ 0 ∧
        ((props k).poly I.omega P.hidden ω.1.1 (P.quot ω.1.1 k)).eval (Chal.x ω.1.2) = 0).card
        : ℝ) ≤ K * D * Fintype.card (F × Chal F) := by
    exact_mod_cast hB3
  -- Add up.
  refine le_trans (Nat.cast_le.2 (card_le_card hsub)) ?_
  refine le_trans (Nat.cast_le.2
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))) ?_
  push_cast
  calc _ ≤ Fintype.card (F × Chal F) * (K : ℝ) + ε * Fintype.card (PChal F) +
          K * D * Fintype.card (F × Chal F) := add_le_add (add_le_add hB1 hB2) hB3'
    _ = ε * Fintype.card (PChal F) + (K + K * D) * Fintype.card (F × Chal F) := by ring

open Classical in
/-- The same bound as a probability: at most `ε + (K + K D) / |F|`. -/
theorem props_knowledgeSound_prob [Fintype F] [DecidableEq F] (cs : CS F m) (h1 : K1 cs)
    (h2 : K2 cs) (h3 : K3 cs) (I : Index F) (inst : ℕ → F[X])
    (rel : (Fin m → F[X]) → (ℕ → F[X]) → Prop) (ε : ℝ)
    (hH2 : KnowledgeSound (acceptH2 cs I inst) (fun P => rel P.hidden P.advice)
      (fun P => P.Bounded I.n I.d) ε)
    (K D : ℕ) (props : ℕ → Property F m) (P : PProver F m)
    (hP : ∀ βp, (P.toProver βp).Bounded I.n I.d)
    (hD : ∀ βp, ∀ k < K, ((props k).poly I.omega P.hidden βp (P.quot βp k)).natDegree ≤ D) :
    ((univ.filter fun ω : PChal F => acceptProps cs I inst K props P ω ∧
        ¬ (rel P.hidden (P.rest ω.1.1).advice ∧
          ∀ k < K, (props k).Holds I.omega P.hidden ω.1.1)).card : ℝ) /
        Fintype.card (PChal F) ≤
      ε + (K + K * D) / Fintype.card F := by
  have h := props_knowledgeSound cs h1 h2 h3 I inst rel ε hH2 K D props P hP hD
  have hpos : (0 : ℝ) < Fintype.card (PChal F) := Nat.cast_pos.2 Fintype.card_pos
  have hF : (Fintype.card F : ℝ) ≠ 0 := (Nat.cast_pos.2 Fintype.card_pos).ne'
  have hcard : (Fintype.card (PChal F) : ℝ) = Fintype.card (F × Chal F) * Fintype.card F := by
    rw [Fintype.card_prod (F × Chal F) F]
    push_cast
    ring
  rw [div_le_iff₀ hpos]
  calc _ ≤ ε * Fintype.card (PChal F) + (K + K * D) * Fintype.card (F × Chal F) := h
    _ = (ε + (K + K * D) / Fintype.card F) * Fintype.card (PChal F) := by
        rw [hcard]
        field_simp

/-- **`Random` coefficients.** With `λ_j = β^j` for a `β` drawn after Δ, if some hidden column
doesn't vanish on `S`, the combination `∑_j β^j f_j` vanishes on `S` for at most `m - 1`
values of `β`. -/
theorem random_combination [Fintype F] [DecidableEq F] (f : Fin m → F[X]) (ω : F)
    (S : Finset ℕ) :
    (univ.filter fun β : F => (∀ s ∈ S, (∑ j : Fin m, C (β ^ (j : ℕ)) * f j).eval (ω ^ s) = 0) ∧
      ¬ ∀ j, ∀ s ∈ S, (f j).eval (ω ^ s) = 0).card ≤ m - 1 := by
  by_cases hall : ∀ j, ∀ s ∈ S, (f j).eval (ω ^ s) = 0
  · calc _ = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro β _ hβ
          exact hβ.2 hall
      _ ≤ m - 1 := Nat.zero_le _
  · push Not at hall
    obtain ⟨j0, s0, hs0, hne⟩ := hall
    calc _ ≤ (univ.filter fun β : F => ∑ j, (f j).eval (ω ^ s0) * β ^ (j : ℕ) = 0).card := by
          apply card_le_card
          intro β hβ
          simp only [mem_filter, mem_univ, true_and] at hβ ⊢
          have h0 := hβ.1 s0 hs0
          simp only [eval_finsetSum, eval_mul, eval_C] at h0
          calc ∑ j, (f j).eval (ω ^ s0) * β ^ (j : ℕ)
              = ∑ j : Fin m, β ^ (j : ℕ) * (f j).eval (ω ^ s0) := sum_congr rfl fun j _ => mul_comm _ _
            _ = 0 := h0
      _ ≤ m - 1 := card_sum_pow_eq_zero_le (fun j => (f j).eval (ω ^ s0)) ⟨j0, hne⟩

end DeltaLean
