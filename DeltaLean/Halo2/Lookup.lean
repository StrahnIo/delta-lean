import DeltaLean.Halo2.Vanishing
import Zcash.Snark.Soundness.Argument.Lookup
import Zcash.Snark.Soundness.Argument.RunningProduct

/-!
# halo2's lookup argument

Given the vanishing argument's conclusion for one lookup's five constraints, this file proves the
lookup relation: on every usable row, the lookup's input tuple is one of its table tuples on the
usable rows, except for few `θ, β, γ`. The steps are halo2's:

* the five constraints on the rows (`lookup_rows`): `Z = 1` on row 0, `Z ∈ {0, 1}` on row `u`,
  the running-product step on every usable row, `A' = S'` on row 0, and on every later usable
  row `A' = S'` or `A'` repeats the row above;
* telescoping the running product (Ironwood's `prod_eq_or_factor_eq_zero`): the products of
  `(A' + β)(S' + γ)` and of `(input + β)(table + γ)` over the usable rows agree, or a factor of the
  second vanished;
* the multiset step: unless `β, γ` are bad, the permuted input and the compressed input are the
  same multiset, and so are the permuted table and the compressed table (Ironwood's
  `card_eval_prod_eq_le` counts the bad `β` or `γ`);
* the run structure (Ironwood's `run_structure`): every permuted input value is a permuted table
  value, so every compressed input is a compressed table value (`lookup_chain`);
* decompression: unless `θ` is bad, equal compressions of a failing row's input tuple and a table
  tuple are impossible (`card_thetaBad_le`).

The failing lookup and row are fixed before any challenge, from the round-1 polynomials, so each
challenge's bad set is for that row alone. `lookups_knowledge` combines this with the vanishing
argument.

All of it is over any finite field. Ironwood states its own lookup lemmas
(`lookup_subset_of_prod_eval_eq`, `lookup_multisets_of_prod_eval_eq`, `lookup_row_*`) over the
Pallas field `Fp` and CompPoly's polynomials, so this file uses only its field-generic kernel.
-/

open Finset Polynomial

noncomputable section

namespace DeltaLean

variable {F : Type*} [Field F] {m : ℕ}

/-! ## What the lookups need of the layout and of the circuit -/

/-- The rows of the domain: `u` usable rows `0, …, u - 1`, then row `u`, where halo2's
`ℓ_0, ℓ_last, ℓ_blind` (`known 0, 1, 2`) behave as its key generation makes them: `ℓ_0` is nonzero
at row 0, `ℓ_last` at row `u`, and `1 - (ℓ_last + ℓ_blind)` on every usable row. -/
structure Index.Rows (I : Index F) (u : ℕ) : Prop where
  usable_lt : u < I.n
  l0 : (I.known 0).eval 1 ≠ 0
  lLast : (I.known 1).eval (I.omega ^ u) ≠ 0
  active : ∀ j < u, 1 - ((I.known 1).eval (I.omega ^ j) + (I.known 2).eval (I.omega ^ j)) ≠ 0

/-- halo2's requirements on a lookup (`lookup::Argument::new`): as many input as table
expressions, all of them reading round-1 columns only. -/
def Lookup.WF (l : Lookup F m) : Prop :=
  l.inputs.length = l.table.length ∧ (∀ e ∈ l.inputs, e.round1 = true) ∧
    ∀ e ∈ l.table, e.round1 = true

/-- The values of `es` at row `j`, for the round-1 polynomials. -/
def rowTuple (I : Index F) (inst : ℕ → F[X]) (hidden : Fin m → F[X]) (advice : ℕ → F[X])
    (es : List (Expr F m)) (j : ℕ) : List F :=
  es.map (Expr.eval (rowEnv I inst hidden advice j))

/-- **halo2's relation, lookup part**: on every usable row, each lookup's input tuple is one of
its table tuples on the usable rows. -/
def LookupsHold (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (u : ℕ) (hidden : Fin m → F[X])
    (advice : ℕ → F[X]) : Prop :=
  ∀ l ∈ cs.lookups, ∀ i < u, ∃ i' < u,
    rowTuple I inst hidden advice l.inputs i = rowTuple I inst hidden advice l.table i'

/-- The widest lookup, `K`. -/
def maxLookupWidth (cs : CS F m) : ℕ := (cs.lookups.map fun l => l.inputs.length).foldr max 0

/-! ## The rows of one lookup -/

/-- Lookup `k`'s grand product `Z` at row `j`. -/
def lkZ (I : Index F) (P : Prover F m) (k : ℕ) (θ β γ : F) (j : ℕ) : F :=
  (P.products θ β γ (2 * k + 1)).eval (I.omega ^ j)

/-- Lookup `k`'s permuted input `A'` at row `j`. -/
def lkA (I : Index F) (P : Prover F m) (k : ℕ) (θ : F) (j : ℕ) : F :=
  (P.permuted θ (2 * k)).eval (I.omega ^ j)

/-- Lookup `k`'s permuted table `S'` at row `j`. -/
def lkS (I : Index F) (P : Prover F m) (k : ℕ) (θ : F) (j : ℕ) : F :=
  (P.permuted θ (2 * k + 1)).eval (I.omega ^ j)

/-- The `θ`-compression of `es` at row `j`, `∑_i θ^{K-1-i} e_i(ω^j)`, for the round-1
polynomials. -/
def compressAt (I : Index F) (inst : ℕ → F[X]) (hidden : Fin m → F[X]) (advice : ℕ → F[X])
    (θ : F) (es : List (Expr F m)) (j : ℕ) : F :=
  foldY θ (rowTuple I inst hidden advice es j)

/-- Lookup `l`'s compressed input at row `j`. -/
def cIn (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (l : Lookup F m) (θ : F) (j : ℕ) : F :=
  compressAt I inst P.hidden P.advice θ l.inputs j

/-- Lookup `l`'s compressed table at row `j`. -/
def cTb (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (l : Lookup F m) (θ : F) (j : ℕ) : F :=
  compressAt I inst P.hidden P.advice θ l.table j

theorem eval_foldl_compress (θ : F) (ρ : Env F m) : ∀ (es : List (Expr F m)) (acc : Expr F m),
    (es.foldl (fun acc e => Expr.add (Expr.scale acc θ) e) acc).eval ρ =
      (es.map (Expr.eval ρ)).foldl (fun a v => a * θ + v) (acc.eval ρ)
  | [], _ => rfl
  | e :: es, acc => by
    simp only [List.foldl_cons, List.map_cons]
    rw [eval_foldl_compress θ ρ es]
    rfl

theorem eval_compress (θ : F) (ρ : Env F m) (es : List (Expr F m)) :
    (compress θ es).eval ρ = foldY θ (es.map (Expr.eval ρ)) :=
  eval_foldl_compress θ ρ es _

theorem mem_lookupsConstraints (θ β γ : F) : ∀ (k0 : ℕ) (ls : List (Lookup F m)) (i : ℕ)
    (hi : i < ls.length), ∀ g ∈ lookupConstraints θ β γ (k0 + i) ls[i],
      g ∈ lookupsConstraints θ β γ k0 ls
  | _, [], _, hi => absurd hi (by simp)
  | k0, l :: ls, 0, _ => fun g hg => by
    simp only [lookupsConstraints]
    exact List.mem_append.2 (Or.inl (by simpa using hg))
  | k0, l :: ls, i + 1, hi => fun g hg => by
    simp only [lookupsConstraints]
    refine List.mem_append.2 (Or.inr (mem_lookupsConstraints θ β γ (k0 + 1) ls i
      (by simpa using hi) g ?_))
    rw [show k0 + 1 + i = k0 + (i + 1) by omega]
    simpa using hg

theorem mem_constraints_of_lookup (cs : CS F m) (θ β γ : F) (k : ℕ)
    (hk : k < cs.lookups.length) :
    ∀ g ∈ lookupConstraints θ β γ k cs.lookups[k], g ∈ constraints cs θ β γ := by
  intro g hg
  rw [constraints]
  refine List.mem_append.2 (Or.inr (mem_lookupsConstraints θ β γ 0 cs.lookups k hk g ?_))
  simpa using hg

/-- What lookup `k`'s five constraints say on the rows. -/
structure LookupRows (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (u : ℕ) (θ β γ : F)
    (k : ℕ) (l : Lookup F m) : Prop where
  z0 : lkZ I P k θ β γ 0 = 1
  zu : lkZ I P k θ β γ u = 0 ∨ lkZ I P k θ β γ u = 1
  step : ∀ j < u, lkZ I P k θ β γ (j + 1) * ((lkA I P k θ j + β) * (lkS I P k θ j + γ)) =
    lkZ I P k θ β γ j * ((cIn I inst P l θ j + β) * (cTb I inst P l θ j + γ))
  a0 : lkA I P k θ 0 = lkS I P k θ 0
  run : ∀ j, j + 1 < u →
    lkA I P k θ (j + 1) = lkS I P k θ (j + 1) ∨ lkA I P k θ (j + 1) = lkA I P k θ j

/-- **The five lookup constraints, read on the rows.** -/
theorem lookup_rows (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (u : ℕ)
    (hI : I.Rows u) (homega : I.omega ^ I.n = 1) (θ β γ : F)
    (hv : ConstraintsVanish cs I inst P θ β γ) (k : ℕ) (hk : k < cs.lookups.length)
    (hwf : (cs.lookups[k]).WF) : LookupRows I inst P u θ β γ k cs.lookups[k] := by
  have hn : I.n ≠ 0 := by have := hI.usable_lt; omega
  have hω : I.omega ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn] at homega
    exact zero_ne_one homega
  have hcomp : ∀ es : List (Expr F m), (∀ e ∈ es, e.round1 = true) → ∀ j : ℕ,
      (compress θ es).eval ((proverPolys I inst P θ β γ).env I.omega (I.omega ^ j)) =
        compressAt I inst P.hidden P.advice θ es j := by
    intro es hes j
    rw [eval_compress, compressAt, rowTuple, rowEnv]
    congr 1
    exact List.map_congr_left fun e he => Expr.eval_round1 I inst P θ β γ _ _ e (hes e he)
  have hmem : ∀ g ∈ lookupConstraints θ β γ k cs.lookups[k], ∀ j < I.n,
      g.eval ((proverPolys I inst P θ β γ).env I.omega (I.omega ^ j)) = 0 :=
    fun g hg j hj => hv g (mem_constraints_of_lookup cs θ β γ k hk g hg) j hj
  simp only [lookupConstraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hmem
  obtain ⟨h1, h2, h3, h4, h5⟩ := hmem
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `ℓ_0 (1 - Z) = 0` on row 0
    have h := h1 0 (Nat.pos_of_ne_zero hn)
    simp only [Expr.eval, Polys.env, proverPolys, Expr.l0, Expr.one, Expr.sub, pow_zero,
      zpow_zero, mul_one, ← sub_eq_add_neg] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hI.l0
    · simp only [lkZ, pow_zero]
      exact (sub_eq_zero.1 h).symm
  · -- `ℓ_last (Z² - Z) = 0` on row `u`
    have h := h2 u hI.usable_lt
    simp only [Expr.eval, Polys.env, proverPolys, Expr.lLast, Expr.sub, zpow_zero, mul_one,
      ← sub_eq_add_neg] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hI.lLast
    · have h' : lkZ I P k θ β γ u * (lkZ I P k θ β γ u - 1) = 0 := by
        simp only [lkZ]
        linear_combination h
      rcases mul_eq_zero.1 h' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (sub_eq_zero.1 h')
  · -- the running-product step on every usable row
    intro j hj
    have h := h3 j (by have := hI.usable_lt; omega)
    simp only [Expr.eval, Expr.sub, Expr.active, Expr.one, Expr.lLast, Expr.lBlind,
      ← sub_eq_add_neg] at h
    rw [hcomp _ hwf.2.1 j, hcomp _ hwf.2.2 j] at h
    simp only [Polys.env, proverPolys, zpow_zero, zpow_one, mul_one] at h
    rw [← pow_succ] at h
    rcases mul_eq_zero.1 h with h | h
    · simp only [lkZ, lkA, lkS, cIn, cTb]
      linear_combination h
    · exact absurd h (hI.active j hj)
  · -- `ℓ_0 (A' - S') = 0` on row 0
    have h := h4 0 (Nat.pos_of_ne_zero hn)
    simp only [Expr.eval, Polys.env, proverPolys, Expr.l0, Expr.sub, pow_zero, zpow_zero,
      mul_one, ← sub_eq_add_neg] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hI.l0
    · simp only [lkA, lkS, pow_zero]
      exact sub_eq_zero.1 h
  · -- `(A' - S') (A' - A'(ω⁻¹ X)) = 0` on every usable row after the first
    intro j hj
    have h := h5 (j + 1) (by have := hI.usable_lt; omega)
    simp only [Expr.eval, Polys.env, proverPolys, Expr.sub, Expr.active, Expr.one, Expr.lLast,
      Expr.lBlind, zpow_zero, zpow_neg_one, mul_one, ← sub_eq_add_neg] at h
    have hprev : I.omega ^ (j + 1) * I.omega⁻¹ = I.omega ^ j := by
      rw [pow_succ, mul_inv_cancel_right₀ hω]
    rw [hprev] at h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · left
        simp only [lkA, lkS]
        exact sub_eq_zero.1 h
      · right
        simp only [lkA]
        exact sub_eq_zero.1 h
    · exact absurd h (hI.active (j + 1) hj)

/-! ## From the rows to the lookup -/

/-- The multiset `{f 0, …, f (u - 1)}`. -/
def rowsMS (u : ℕ) (f : ℕ → F) : Multiset F := (range u).val.map f

theorem prod_rowsMS (u : ℕ) (f : ℕ → F) (x : F) :
    ((rowsMS u f).map fun v => x + v).prod = ∏ j ∈ range u, (f j + x) := by
  rw [rowsMS, Multiset.map_map, Finset.prod_eq_multiset_prod]
  congr 1
  exact Multiset.map_congr rfl fun j _ => by simp [add_comm]

omit [Field F] in
theorem card_rowsMS (u : ℕ) (f : ℕ → F) : Multiset.card (rowsMS u f) = u := by
  simp [rowsMS]

omit [Field F] in
theorem mem_rowsMS {u : ℕ} {f : ℕ → F} {v : F} : v ∈ rowsMS u f ↔ ∃ j < u, f j = v := by
  simp [rowsMS]

/-- `θ` is bad for row `i` of lookup `l`: it compresses the row's input tuple onto some table
tuple on a usable row. -/
def ThetaBad (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (u : ℕ) (l : Lookup F m) (i : ℕ)
    (θ : F) : Prop :=
  ∃ i' < u, cIn I inst P l θ i = cTb I inst P l θ i'

/-- `β` is bad for lookup `k` (after `θ`): it cancels a compressed input, or the permuted inputs
and the compressed inputs differ as multisets yet their `β`-products agree, or they agree but the
permuted and compressed tables differ and the `β`-product is 0. -/
def BetaBad (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (u k : ℕ) (l : Lookup F m)
    (θ β : F) : Prop :=
  (∃ j < u, cIn I inst P l θ j + β = 0) ∨
    (rowsMS u (lkA I P k θ) ≠ rowsMS u (cIn I inst P l θ) ∧
      ∏ j ∈ range u, (lkA I P k θ j + β) = ∏ j ∈ range u, (cIn I inst P l θ j + β)) ∨
    (rowsMS u (lkA I P k θ) = rowsMS u (cIn I inst P l θ) ∧
      rowsMS u (lkS I P k θ) ≠ rowsMS u (cTb I inst P l θ) ∧
      ∏ j ∈ range u, (lkA I P k θ j + β) = 0)

/-- `γ` is bad for lookup `k` (after `θ, β`): it cancels a compressed table value, or it is a root
of the two-product difference that a good `β` leaves nonzero. -/
def GammaBad (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (u k : ℕ) (l : Lookup F m)
    (θ β γ : F) : Prop :=
  (∃ j < u, cTb I inst P l θ j + γ = 0) ∨
    (rowsMS u (lkA I P k θ) ≠ rowsMS u (cIn I inst P l θ) ∧
      ∏ j ∈ range u, (lkA I P k θ j + β) ≠ ∏ j ∈ range u, (cIn I inst P l θ j + β) ∧
      (∏ j ∈ range u, (lkA I P k θ j + β)) * ∏ j ∈ range u, (lkS I P k θ j + γ) =
        (∏ j ∈ range u, (cIn I inst P l θ j + β)) * ∏ j ∈ range u, (cTb I inst P l θ j + γ)) ∨
    (rowsMS u (lkA I P k θ) = rowsMS u (cIn I inst P l θ) ∧
      rowsMS u (lkS I P k θ) ≠ rowsMS u (cTb I inst P l θ) ∧
      ∏ j ∈ range u, (lkS I P k θ j + γ) = ∏ j ∈ range u, (cTb I inst P l θ j + γ))

/-- **The lookup argument on the rows.** From the five constraints, a compressed input on a usable
row is a compressed table value on a usable row, unless `β` or `γ` is bad. -/
theorem lookup_chain (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (u k : ℕ)
    (l : Lookup F m) (θ β γ : F) (h : LookupRows I inst P u θ β γ k l) (i : ℕ) (hi : i < u) :
    ThetaBad I inst P u l i θ ∨ BetaBad I inst P u k l θ β ∨ GammaBad I inst P u k l θ β γ := by
  rcases Zcash.Snark.prod_eq_or_factor_eq_zero (lkZ I P k θ β γ)
      (fun j => (cIn I inst P l θ j + β) * (cTb I inst P l θ j + γ))
      (fun j => (lkA I P k θ j + β) * (lkS I P k θ j + γ)) h.step h.z0 h.zu
    with hprod | ⟨j, hj, h0⟩
  · simp only [prod_mul_distrib] at hprod
    by_cases hA : rowsMS u (lkA I P k θ) = rowsMS u (cIn I inst P l θ)
    · by_cases hS : rowsMS u (lkS I P k θ) = rowsMS u (cTb I inst P l θ)
      · -- the multisets agree: the run structure carries an input to the table
        left
        obtain ⟨n', rfl⟩ : ∃ n', u = n' + 1 := ⟨u - 1, by omega⟩
        have hrun := Zcash.Snark.run_structure (fun i : Fin (n' + 1) => lkA I P k θ i)
          (fun i => lkS I P k θ i) 0 (by simpa using h.a0) (Or.inl (by simpa using h.a0))
          (fun i => by
            have := h.run i (by have := i.isLt; omega)
            simpa using this)
        have h1 : cIn I inst P l θ i ∈ rowsMS (n' + 1) (lkA I P k θ) := by
          rw [hA]
          exact mem_rowsMS.2 ⟨i, hi, rfl⟩
        obtain ⟨i0, hi0, hai0⟩ := mem_rowsMS.1 h1
        obtain ⟨i1, hi1⟩ := hrun ⟨i0, hi0⟩
        have hi1' : lkA I P k θ i0 = lkS I P k θ i1 := hi1
        have h2 : lkS I P k θ i1 ∈ rowsMS (n' + 1) (cTb I inst P l θ) := by
          rw [← hS]
          exact mem_rowsMS.2 ⟨i1, i1.isLt, rfl⟩
        obtain ⟨i', hi', hti'⟩ := mem_rowsMS.1 h2
        exact (⟨i', hi', by rw [← hai0, hi1', ← hti']⟩ :
          ∃ i' < n' + 1, cIn I inst P l θ i = cTb I inst P l θ i')
      · have hAprod : ∏ j ∈ range u, (lkA I P k θ j + β) =
            ∏ j ∈ range u, (cIn I inst P l θ j + β) := by
          rw [← prod_rowsMS, ← prod_rowsMS, hA]
        by_cases hz : ∏ j ∈ range u, (lkA I P k θ j + β) = 0
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hA, hS, hz⟩)))
        · rw [← hAprod] at hprod
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hA, hS, mul_left_cancel₀ hz hprod⟩)))
    · by_cases hb : ∏ j ∈ range u, (lkA I P k θ j + β) = ∏ j ∈ range u, (cIn I inst P l θ j + β)
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hA, hb⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, hb, hprod⟩)))
  · rcases mul_eq_zero.1 h0 with h0 | h0
    · exact Or.inr (Or.inl (Or.inl ⟨j, mem_range.1 hj, h0⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨j, mem_range.1 hj, h0⟩))

/-! ## Counting the bad challenges -/

theorem foldl_zipWith_sub (θ : F) : ∀ (v w : List F) (a b : F), v.length = w.length →
    (List.zipWith (· - ·) v w).foldl (fun acc x => acc * θ + x) (a - b) =
      v.foldl (fun acc x => acc * θ + x) a - w.foldl (fun acc x => acc * θ + x) b
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: v, y :: w, a, b, h => by
    simp only [List.zipWith_cons_cons, List.foldl_cons]
    rw [show (a - b) * θ + (x - y) = (a * θ + x) - (b * θ + y) by ring]
    exact foldl_zipWith_sub θ v w _ _ (by simpa using h)

theorem foldY_sub (θ : F) (v w : List F) (h : v.length = w.length) :
    foldY θ v - foldY θ w = foldY θ (List.zipWith (· - ·) v w) := by
  simp only [foldY]
  rw [← foldl_zipWith_sub θ v w 0 0 h, sub_zero]

theorem exists_ne_zero_zipWith_sub : ∀ (v w : List F), v.length = w.length → v ≠ w →
    ∃ d ∈ List.zipWith (· - ·) v w, d ≠ 0
  | [], [], _, h => absurd rfl h
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: v, y :: w, hl, h => by
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨d, hd, hne⟩ := exists_ne_zero_zipWith_sub v w (by simpa using hl)
        (fun hvw => h (by rw [hvw]))
      exact ⟨d, by simp [hd], hne⟩
    · exact ⟨x - y, by simp, sub_ne_zero.2 hxy⟩

open Classical in
/-- **Decompression.** If row `i`'s input tuple is none of the table tuples on the usable rows,
at most `u (K - 1)` values of `θ` compress it onto one of them. -/
theorem card_thetaBad_le [Fintype F] [DecidableEq F] (I : Index F) (inst : ℕ → F[X])
    (P : Prover F m) (u : ℕ) (l : Lookup F m) (i : ℕ) (hlen : l.inputs.length = l.table.length)
    (hfail : ∀ i' < u, rowTuple I inst P.hidden P.advice l.inputs i ≠
      rowTuple I inst P.hidden P.advice l.table i') :
    (univ.filter fun θ : F => ThetaBad I inst P u l i θ).card ≤ u * (l.inputs.length - 1) := by
  have hl : ∀ i', (rowTuple I inst P.hidden P.advice l.inputs i).length =
      (rowTuple I inst P.hidden P.advice l.table i').length := by
    intro i'
    simp [rowTuple, hlen]
  calc (univ.filter fun θ : F => ThetaBad I inst P u l i θ).card
      ≤ ((range u).biUnion fun i' => univ.filter fun θ : F =>
          foldY θ (List.zipWith (· - ·) (rowTuple I inst P.hidden P.advice l.inputs i)
            (rowTuple I inst P.hidden P.advice l.table i')) = 0).card := by
        apply card_le_card
        intro θ hθ
        simp only [mem_filter, mem_univ, true_and, ThetaBad] at hθ
        obtain ⟨i', hi', heq⟩ := hθ
        simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
        refine ⟨i', hi', ?_⟩
        rw [← foldY_sub θ _ _ (hl i'), sub_eq_zero]
        exact heq
    _ ≤ ∑ i' ∈ range u, (univ.filter fun θ : F =>
          foldY θ (List.zipWith (· - ·) (rowTuple I inst P.hidden P.advice l.inputs i)
            (rowTuple I inst P.hidden P.advice l.table i')) = 0).card := card_biUnion_le
    _ ≤ ∑ _i' ∈ range u, (l.inputs.length - 1) := by
        apply sum_le_sum
        intro i' hi'
        refine (card_foldY_eq_zero_le _ (exists_ne_zero_zipWith_sub _ _ (hl i')
          (hfail i' (mem_range.1 hi')))).trans ?_
        simp [rowTuple, hlen]
    _ = u * (l.inputs.length - 1) := by simp

theorem card_exists_add_eq_zero_le [Fintype F] [DecidableEq F] (u : ℕ) (f : ℕ → F) :
    (univ.filter fun x : F => ∃ j < u, f j + x = 0).card ≤ u := by
  calc (univ.filter fun x : F => ∃ j < u, f j + x = 0).card
      ≤ ((range u).image fun j => -f j).card := by
        apply card_le_card
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        obtain ⟨j, hj, h0⟩ := hx
        exact mem_image.2 ⟨j, mem_range.2 hj, by linear_combination -h0⟩
    _ ≤ (range u).card := card_image_le
    _ = u := card_range u

/-- `c₁ ∏_j (X + s_j) - c₂ ∏_j (X + t_j)`. -/
def twoProdPoly (u : ℕ) (c₁ c₂ : F) (s t : ℕ → F) : F[X] :=
  C c₁ * ∏ j ∈ range u, (X + C (s j)) - C c₂ * ∏ j ∈ range u, (X + C (t j))

theorem natDegree_prodX (u : ℕ) (f : ℕ → F) : (∏ j ∈ range u, (X + C (f j))).natDegree = u := by
  rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_add_C (f j)]
  simp

theorem coeff_prodX (u : ℕ) (f : ℕ → F) : (∏ j ∈ range u, (X + C (f j))).coeff u = 1 := by
  have h := (monic_prod_of_monic (range u) (fun j => X + C (f j))
    fun j _ => monic_X_add_C (f j)).coeff_natDegree
  rwa [natDegree_prodX] at h

/-- **Schwartz–Zippel in `γ`, once `β` separates the two sides.** For `c₁ ≠ c₂`, at most `u`
values of `γ` make `c₁ ∏ (s_j + γ) = c₂ ∏ (t_j + γ)`. -/
theorem card_twoProd_le [Fintype F] [DecidableEq F] (u : ℕ) (c₁ c₂ : F) (s t : ℕ → F)
    (h : c₁ ≠ c₂) :
    (univ.filter fun γ : F =>
      c₁ * ∏ j ∈ range u, (s j + γ) = c₂ * ∏ j ∈ range u, (t j + γ)).card ≤ u := by
  have hne : twoProdPoly u c₁ c₂ s t ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : F[X] => p.coeff u) h0
    simp only [twoProdPoly, coeff_sub, coeff_C_mul, coeff_prodX, mul_one, coeff_zero] at hc
    exact h (sub_eq_zero.1 hc)
  have hdeg : (twoProdPoly u c₁ c₂ s t).natDegree ≤ u :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (natDegree_prodX u s).le)
      ((natDegree_C_mul_le _ _).trans (natDegree_prodX u t).le))
  calc (univ.filter fun γ : F =>
          c₁ * ∏ j ∈ range u, (s j + γ) = c₂ * ∏ j ∈ range u, (t j + γ)).card
      ≤ (univ.filter fun γ : F => (twoProdPoly u c₁ c₂ s t).eval γ = 0).card := by
        apply card_le_card
        intro γ hγ
        simp only [mem_filter, mem_univ, true_and] at hγ ⊢
        simp only [twoProdPoly, eval_sub, eval_mul, eval_C, eval_prod, eval_add, eval_X]
        rw [sub_eq_zero]
        simpa [add_comm] using hγ
    _ ≤ (twoProdPoly u c₁ c₂ s t).natDegree := card_roots_le _ hne
    _ ≤ u := hdeg

open Classical in
/-- At most `2u` bad values of `β` for each `θ`. -/
theorem card_betaBad_le [Fintype F] [DecidableEq F] (I : Index F) (inst : ℕ → F[X])
    (P : Prover F m) (u k : ℕ) (l : Lookup F m) (θ : F) :
    (univ.filter fun β : F => BetaBad I inst P u k l θ β).card ≤ 2 * u := by
  have hE2 : (univ.filter fun β : F =>
      (rowsMS u (lkA I P k θ) ≠ rowsMS u (cIn I inst P l θ) ∧
        ∏ j ∈ range u, (lkA I P k θ j + β) = ∏ j ∈ range u, (cIn I inst P l θ j + β)) ∨
      (rowsMS u (lkA I P k θ) = rowsMS u (cIn I inst P l θ) ∧
        rowsMS u (lkS I P k θ) ≠ rowsMS u (cTb I inst P l θ) ∧
        ∏ j ∈ range u, (lkA I P k θ j + β) = 0)).card ≤ u := by
    by_cases hA : rowsMS u (lkA I P k θ) = rowsMS u (cIn I inst P l θ)
    · refine (card_le_card ?_).trans (card_exists_add_eq_zero_le u (lkA I P k θ))
      intro β hβ
      simp only [mem_filter, mem_univ, true_and] at hβ ⊢
      rcases hβ with ⟨h1, -⟩ | ⟨-, -, h3⟩
      · exact absurd hA h1
      · obtain ⟨j, hj, h0⟩ := prod_eq_zero_iff.1 h3
        exact ⟨j, mem_range.1 hj, h0⟩
    · have hIW := Zcash.Snark.card_eval_prod_eq_le hA
      refine (card_le_card ?_).trans (hIW.trans (by simp [card_rowsMS]))
      intro β hβ
      simp only [mem_filter, mem_univ, true_and] at hβ ⊢
      rcases hβ with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [prod_rowsMS, prod_rowsMS]
        exact h2
      · exact absurd h1 hA
  calc (univ.filter fun β : F => BetaBad I inst P u k l θ β).card
      ≤ ((univ.filter fun β : F => ∃ j < u, cIn I inst P l θ j + β = 0) ∪
          univ.filter fun β : F =>
            (rowsMS u (lkA I P k θ) ≠ rowsMS u (cIn I inst P l θ) ∧
              ∏ j ∈ range u, (lkA I P k θ j + β) = ∏ j ∈ range u, (cIn I inst P l θ j + β)) ∨
            (rowsMS u (lkA I P k θ) = rowsMS u (cIn I inst P l θ) ∧
              rowsMS u (lkS I P k θ) ≠ rowsMS u (cTb I inst P l θ) ∧
              ∏ j ∈ range u, (lkA I P k θ j + β) = 0)).card := by
        apply card_le_card
        intro β hβ
        simp only [mem_filter, mem_univ, true_and, mem_union, BetaBad] at hβ ⊢
        exact hβ
    _ ≤ _ := card_union_le _ _
    _ ≤ u + u := Nat.add_le_add (card_exists_add_eq_zero_le u _) hE2
    _ = 2 * u := by ring

open Classical in
/-- At most `2u` bad values of `γ` for each `θ, β`. -/
theorem card_gammaBad_le [Fintype F] [DecidableEq F] (I : Index F) (inst : ℕ → F[X])
    (P : Prover F m) (u k : ℕ) (l : Lookup F m) (θ β : F) :
    (univ.filter fun γ : F => GammaBad I inst P u k l θ β γ).card ≤ 2 * u := by
  have hG2 : (univ.filter fun γ : F =>
      (rowsMS u (lkA I P k θ) ≠ rowsMS u (cIn I inst P l θ) ∧
        ∏ j ∈ range u, (lkA I P k θ j + β) ≠ ∏ j ∈ range u, (cIn I inst P l θ j + β) ∧
        (∏ j ∈ range u, (lkA I P k θ j + β)) * ∏ j ∈ range u, (lkS I P k θ j + γ) =
          (∏ j ∈ range u, (cIn I inst P l θ j + β)) * ∏ j ∈ range u, (cTb I inst P l θ j + γ)) ∨
      (rowsMS u (lkA I P k θ) = rowsMS u (cIn I inst P l θ) ∧
        rowsMS u (lkS I P k θ) ≠ rowsMS u (cTb I inst P l θ) ∧
        ∏ j ∈ range u, (lkS I P k θ j + γ) = ∏ j ∈ range u, (cTb I inst P l θ j + γ))).card ≤
      u := by
    by_cases hA : rowsMS u (lkA I P k θ) = rowsMS u (cIn I inst P l θ)
    · by_cases hS : rowsMS u (lkS I P k θ) = rowsMS u (cTb I inst P l θ)
      · refine (card_le_card (t := ∅) ?_).trans (by simp)
        intro γ hγ
        simp only [mem_filter, mem_univ, true_and] at hγ
        rcases hγ with ⟨h1, -⟩ | ⟨-, h2, -⟩
        · exact absurd hA h1
        · exact absurd hS h2
      · have hIW := Zcash.Snark.card_eval_prod_eq_le hS
        refine (card_le_card ?_).trans (hIW.trans (by simp [card_rowsMS]))
        intro γ hγ
        simp only [mem_filter, mem_univ, true_and] at hγ ⊢
        rcases hγ with ⟨h1, -⟩ | ⟨-, -, h3⟩
        · exact absurd hA h1
        · rw [prod_rowsMS, prod_rowsMS]
          exact h3
    · by_cases hb : ∏ j ∈ range u, (lkA I P k θ j + β) = ∏ j ∈ range u, (cIn I inst P l θ j + β)
      · refine (card_le_card (t := ∅) ?_).trans (by simp)
        intro γ hγ
        simp only [mem_filter, mem_univ, true_and] at hγ
        rcases hγ with ⟨-, h2, -⟩ | ⟨h1, -⟩
        · exact absurd hb h2
        · exact absurd h1 hA
      · refine (card_le_card ?_).trans (card_twoProd_le u _ _ (lkS I P k θ) (cTb I inst P l θ) hb)
        intro γ hγ
        simp only [mem_filter, mem_univ, true_and] at hγ ⊢
        rcases hγ with ⟨-, -, h3⟩ | ⟨h1, -⟩
        · exact h3
        · exact absurd h1 hA
  calc (univ.filter fun γ : F => GammaBad I inst P u k l θ β γ).card
      ≤ ((univ.filter fun γ : F => ∃ j < u, cTb I inst P l θ j + γ = 0) ∪
          univ.filter fun γ : F =>
            (rowsMS u (lkA I P k θ) ≠ rowsMS u (cIn I inst P l θ) ∧
              ∏ j ∈ range u, (lkA I P k θ j + β) ≠ ∏ j ∈ range u, (cIn I inst P l θ j + β) ∧
              (∏ j ∈ range u, (lkA I P k θ j + β)) * ∏ j ∈ range u, (lkS I P k θ j + γ) =
                (∏ j ∈ range u, (cIn I inst P l θ j + β)) *
                  ∏ j ∈ range u, (cTb I inst P l θ j + γ)) ∨
            (rowsMS u (lkA I P k θ) = rowsMS u (cIn I inst P l θ) ∧
              rowsMS u (lkS I P k θ) ≠ rowsMS u (cTb I inst P l θ) ∧
              ∏ j ∈ range u, (lkS I P k θ j + γ) = ∏ j ∈ range u, (cTb I inst P l θ j + γ))).card := by
        apply card_le_card
        intro γ hγ
        simp only [mem_filter, mem_univ, true_and, mem_union, GammaBad] at hγ ⊢
        exact hγ
    _ ≤ _ := card_union_le _ _
    _ ≤ u + u := Nat.add_le_add (card_exists_add_eq_zero_le u _) hG2
    _ = 2 * u := by ring

theorem card_filter_fst' {α β : Type*} [Fintype α] [Fintype β] (q : α → Prop)
    [DecidablePred q] :
    (univ.filter fun c : α × β => q c.1).card = (univ.filter q).card * Fintype.card β :=
  card_filter_fst _ q fun _ _ => Iff.rfl

omit [Field F] in
theorem card_chal_theta [Fintype F] (q : F → Prop) [DecidablePred q] :
    (univ.filter fun c : Chal F => q c.1.1.1.1).card =
      (univ.filter q).card * Fintype.card (((F × F) × F) × F) := by
  rw [card_filter_fst' (fun a : ((F × F) × F) × F => q a.1.1.1),
    card_filter_fst' (fun b : (F × F) × F => q b.1.1), card_filter_fst' (fun t : F × F => q t.1),
    card_filter_fst' q]
  simp only [Fintype.card_prod]
  ring

omit [Field F] in
theorem card_chal_beta [Fintype F] (q : F × F → Prop) [DecidablePred q] :
    (univ.filter fun c : Chal F => q c.1.1.1).card =
      (univ.filter q).card * Fintype.card ((F × F) × F) := by
  rw [card_filter_fst' (fun a : ((F × F) × F) × F => q a.1.1),
    card_filter_fst' (fun b : (F × F) × F => q b.1), card_filter_fst' q]
  simp only [Fintype.card_prod]
  ring

omit [Field F] in
theorem card_chal_gamma [Fintype F] (q : (F × F) × F → Prop) [DecidablePred q] :
    (univ.filter fun c : Chal F => q c.1.1).card =
      (univ.filter q).card * Fintype.card (F × F) := by
  rw [card_filter_fst' (fun a : ((F × F) × F) × F => q a.1), card_filter_fst' q]
  simp only [Fintype.card_prod]
  ring

open Classical in
theorem card_chal_thetaBad_le [Fintype F] [DecidableEq F] (I : Index F) (inst : ℕ → F[X])
    (P : Prover F m) (u : ℕ) (l : Lookup F m) (i : ℕ) (hlen : l.inputs.length = l.table.length)
    (hfail : ∀ i' < u, rowTuple I inst P.hidden P.advice l.inputs i ≠
      rowTuple I inst P.hidden P.advice l.table i') :
    (univ.filter fun c : Chal F => ThetaBad I inst P u l i c.1.1.1.1).card ≤
      Fintype.card (((F × F) × F) × F) * (u * (l.inputs.length - 1)) := by
  rw [card_chal_theta (fun θ => ThetaBad I inst P u l i θ), mul_comm (Finset.card _)]
  exact Nat.mul_le_mul_left _ (card_thetaBad_le I inst P u l i hlen hfail)

open Classical in
theorem card_chal_betaBad_le [Fintype F] [DecidableEq F] (I : Index F) (inst : ℕ → F[X])
    (P : Prover F m) (u k : ℕ) (l : Lookup F m) :
    (univ.filter fun c : Chal F => BetaBad I inst P u k l c.1.1.1.1 c.1.1.1.2).card ≤
      Fintype.card (((F × F) × F) × F) * (2 * u) := by
  rw [card_chal_beta (fun t => BetaBad I inst P u k l t.1 t.2)]
  calc _ ≤ Fintype.card F * (2 * u) * Fintype.card ((F × F) × F) :=
        Nat.mul_le_mul_right _ (card_filter_prod_le (fun t : F × F => BetaBad I inst P u k l t.1 t.2)
          (2 * u) fun θ => card_betaBad_le I inst P u k l θ)
    _ = Fintype.card (((F × F) × F) × F) * (2 * u) := by
        simp only [Fintype.card_prod]
        ring

open Classical in
theorem card_chal_gammaBad_le [Fintype F] [DecidableEq F] (I : Index F) (inst : ℕ → F[X])
    (P : Prover F m) (u k : ℕ) (l : Lookup F m) :
    (univ.filter fun c : Chal F => GammaBad I inst P u k l c.1.1.1.1 c.1.1.1.2 c.1.1.2).card ≤
      Fintype.card (((F × F) × F) × F) * (2 * u) := by
  rw [card_chal_gamma (fun b => GammaBad I inst P u k l b.1.1 b.1.2 b.2)]
  calc _ ≤ Fintype.card (F × F) * (2 * u) * Fintype.card (F × F) :=
        Nat.mul_le_mul_right _ (card_filter_prod_le
          (fun b : (F × F) × F => GammaBad I inst P u k l b.1.1 b.1.2 b.2) (2 * u)
          fun t => card_gammaBad_le I inst P u k l t.1 t.2)
    _ = Fintype.card (((F × F) × F) × F) * (2 * u) := by
        simp only [Fintype.card_prod]
        ring

open Classical in
/-- **The lookup argument, as a count.** If every lookup is well formed, the challenges on which
every constraint vanishes on the domain although some lookup fails on some usable row number at
most `|F|^4 (u (K - 1) + 4u)`. -/
theorem card_vanish_not_lookups [Fintype F] [DecidableEq F] (cs : CS F m) (I : Index F)
    (inst : ℕ → F[X]) (u : ℕ) (hI : I.Rows u) (homega : I.omega ^ I.n = 1)
    (hwf : ∀ l ∈ cs.lookups, l.WF) (P : Prover F m) :
    (univ.filter fun c : Chal F =>
        ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) ∧
          ¬ LookupsHold cs I inst u P.hidden P.advice).card ≤
      Fintype.card (((F × F) × F) × F) * (u * (maxLookupWidth cs - 1) + 4 * u) := by
  classical
  by_cases hL : LookupsHold cs I inst u P.hidden P.advice
  · simp [hL]
  -- A failing lookup and row, fixed by the round-1 polynomials before any challenge.
  have hL' := hL
  simp only [LookupsHold] at hL'
  push Not at hL'
  obtain ⟨l, hl, i, hi, hfail⟩ := hL'
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hl
  have hwfk := hwf _ hl
  have hsub : (univ.filter fun c : Chal F =>
        ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) ∧
          ¬ LookupsHold cs I inst u P.hidden P.advice) ⊆
      ((univ.filter fun c : Chal F => ThetaBad I inst P u cs.lookups[k] i c.1.1.1.1) ∪
        univ.filter fun c : Chal F => BetaBad I inst P u k cs.lookups[k] c.1.1.1.1 c.1.1.1.2) ∪
        univ.filter fun c : Chal F =>
          GammaBad I inst P u k cs.lookups[k] c.1.1.1.1 c.1.1.1.2 c.1.1.2 := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    have hrows := lookup_rows cs I inst P u hI homega _ _ _ hc.1 k hk hwfk
    simp only [mem_union, mem_filter, mem_univ, true_and]
    rcases lookup_chain I inst P u k cs.lookups[k] _ _ _ hrows i hi with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hK : cs.lookups[k].inputs.length ≤ maxLookupWidth cs :=
    le_foldr_max _ _ (List.mem_map.2 ⟨_, hl, rfl⟩)
  have hT : (univ.filter fun c : Chal F => ThetaBad I inst P u cs.lookups[k] i c.1.1.1.1).card ≤
      Fintype.card (((F × F) × F) × F) * (u * (maxLookupWidth cs - 1)) :=
    (card_chal_thetaBad_le I inst P u _ i hwfk.1 hfail).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left u (Nat.sub_le_sub_right hK 1)))
  have hB := card_chal_betaBad_le I inst P u k cs.lookups[k]
  have hG := card_chal_gammaBad_le I inst P u k cs.lookups[k]
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ Fintype.card (((F × F) × F) × F) * (u * (maxLookupWidth cs - 1)) +
          Fintype.card (((F × F) × F) × F) * (2 * u) +
          Fintype.card (((F × F) × F) × F) * (2 * u) := Nat.add_le_add (Nat.add_le_add hT hB) hG
    _ = Fintype.card (((F × F) × F) × F) * (u * (maxLookupWidth cs - 1) + 4 * u) := by ring

/-- The lookup argument's error, `(u (K - 1) + 4u) / |F|`. -/
def lookupError [Fintype F] (cs : CS F m) (u : ℕ) : ℝ :=
  ((u * (maxLookupWidth cs - 1) + 4 * u : ℕ) : ℝ) / Fintype.card F

open Classical in
/-- **The lookup argument.** If every lookup is well formed, the challenges on which every
constraint vanishes on the domain although some lookup fails on some usable row are at most a
`(u (K - 1) + 4u) / |F|` fraction of all challenges. -/
theorem lookups_sound [Fintype F] [DecidableEq F] (cs : CS F m) (I : Index F)
    (inst : ℕ → F[X]) (u : ℕ) (hI : I.Rows u) (homega : I.omega ^ I.n = 1)
    (hwf : ∀ l ∈ cs.lookups, l.WF) (P : Prover F m) :
    ((univ.filter fun c : Chal F =>
        ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) ∧
          ¬ LookupsHold cs I inst u P.hidden P.advice).card : ℝ) ≤
      lookupError cs u * Fintype.card (Chal F) :=
  card_le_frac _ _ (card_vanish_not_lookups cs I inst u hI homega hwf P)

open Classical in
/-- **The lookups, from halo2's verifier.** For every bounded prover, the challenges on which
halo2's verifier accepts although some lookup fails on some usable row (for the round-1
polynomials) are at most a `(N - 1 + D_E) / |F| + (u (K - 1) + 4u) / |F|` fraction. -/
theorem lookups_knowledge [Fintype F] [DecidableEq F] (cs : CS F m) (I : Index F)
    (inst : ℕ → F[X]) (u : ℕ) (hI : I.Degrees) (hR : I.Rows u)
    (hinst : ∀ c, (inst c).natDegree < I.n) (hwf : ∀ l ∈ cs.lookups, l.WF) (P : Prover F m)
    (hP : P.Bounded I.n I.d) :
    ((univ.filter fun c : Chal F =>
        acceptH2 cs I inst P c ∧ ¬ LookupsHold cs I inst u P.hidden P.advice).card : ℝ) ≤
      (vanishingError cs I + lookupError cs u) * Fintype.card (Chal F) := by
  classical
  have hsub : (univ.filter fun c : Chal F =>
      acceptH2 cs I inst P c ∧ ¬ LookupsHold cs I inst u P.hidden P.advice) ⊆
      (univ.filter fun c : Chal F => acceptH2 cs I inst P c ∧
        ¬ ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c)) ∪
      univ.filter fun c : Chal F =>
        ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) ∧
          ¬ LookupsHold cs I inst u P.hidden P.advice := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases hv : ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c)
    · exact Or.inr ⟨hv, hc.2⟩
    · exact Or.inl ⟨hc.1, hv⟩
  calc _ ≤ (((univ.filter fun c : Chal F => acceptH2 cs I inst P c ∧
          ¬ ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c)) ∪
        univ.filter fun c : Chal F =>
          ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) ∧
            ¬ LookupsHold cs I inst u P.hidden P.advice).card : ℝ) :=
        Nat.cast_le.2 (card_le_card hsub)
    _ ≤ ((univ.filter fun c : Chal F => acceptH2 cs I inst P c ∧
          ¬ ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c)).card : ℝ) +
        ((univ.filter fun c : Chal F =>
          ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) ∧
            ¬ LookupsHold cs I inst u P.hidden P.advice).card : ℝ) := by
        exact_mod_cast card_union_le _ _
    _ ≤ vanishingError cs I * Fintype.card (Chal F) + lookupError cs u * Fintype.card (Chal F) :=
        add_le_add (vanishing_sound cs I inst hI hinst P hP)
          (lookups_sound cs I inst u hR hI.omega_pow hwf P)
    _ = (vanishingError cs I + lookupError cs u) * Fintype.card (Chal F) := by ring

end DeltaLean
