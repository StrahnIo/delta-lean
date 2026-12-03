import DeltaLean.Relative
import DeltaLean.Counting

/-!
# halo2's vanishing argument

`acceptH2` checks one field identity at the challenge `x`. This file proves what that check buys,
with no assumption about halo2: except for few challenges, every constraint of
`constraints cs θ β γ` (gates, permutation, lookups) vanishes on the whole domain
`ω^0, …, ω^{n-1}`.

* `Expr.toPoly`: a constraint as a polynomial in `X`, a query at rotation `r` of the column
  polynomial `p` being `p(ω^r X)`; `Expr.eval_toPoly` says its value at `x` is what the verifier
  computes from its evaluations.
* `vanishingPoly`: `E(X) = ∑_i y^{N-1-i} g_i(X) - (X^n - 1) h(X)`, so that `acceptH2` holds iff
  `E(x) = 0` (`acceptH2_iff`).
* The `x` step: if `E ≠ 0`, at most `deg E ≤ vanishingDegree cs I` values of `x` pass.
* The `y` step: `y` is drawn after every `g_i` is fixed (they depend on the first three rounds
  and `θ, β, γ` only). If `E = 0` then `∑_i y^{N-1-i} g_i(ω^j) = 0` for every row `j`; if some
  `g_i` doesn't vanish at some row `j*`, fixed before `y`, at most `N - 1` values of `y` do that.
* `card_accept_not_vanish` and `vanishing_sound`: the challenges on which `acceptH2` holds while
  some constraint fails to vanish on the domain are at most a `(N - 1 + D_E) / |F|` fraction.
* `gates_sound`: in particular the gate part of halo2's relation, about the round-1 polynomials.
-/

open Finset Polynomial

noncomputable section

namespace DeltaLean

variable {F : Type*} [Field F] {m : ℕ}

/-! ## Constraints as polynomials -/

/-- A polynomial for each leaf a constraint can query. -/
structure Polys (F : Type*) [Field F] (m : ℕ) where
  selector : ℕ → F[X]
  fixed : ℕ → F[X]
  advice : ℕ → F[X]
  inst : ℕ → F[X]
  hidden : Fin m → F[X]
  known : ℕ → F[X]
  permuted : ℕ → F[X]
  product : ℕ → F[X]

namespace Polys

/-- The evaluations the verifier reads at `x`: a query at rotation `r` reads `x ω^r`. -/
def env (Q : Polys F m) (ω x : F) : Env F m where
  selector s := (Q.selector s).eval x
  fixed c r := (Q.fixed c).eval (x * ω ^ r)
  advice c r := (Q.advice c).eval (x * ω ^ r)
  inst c r := (Q.inst c).eval (x * ω ^ r)
  hidden j r := (Q.hidden j).eval (x * ω ^ r)
  known k := (Q.known k).eval x
  permuted k r := (Q.permuted k).eval (x * ω ^ r)
  product k r := (Q.product k).eval (x * ω ^ r)

/-- Every polynomial has degree at most `D`. -/
structure DegLE (Q : Polys F m) (D : ℕ) : Prop where
  selector : ∀ s, (Q.selector s).natDegree ≤ D
  fixed : ∀ c, (Q.fixed c).natDegree ≤ D
  advice : ∀ c, (Q.advice c).natDegree ≤ D
  inst : ∀ c, (Q.inst c).natDegree ≤ D
  hidden : ∀ j, (Q.hidden j).natDegree ≤ D
  known : ∀ k, (Q.known k).natDegree ≤ D
  permuted : ∀ k, (Q.permuted k).natDegree ≤ D
  product : ∀ k, (Q.product k).natDegree ≤ D

end Polys

/-- The polynomials behind the verifier's evaluations, for prover `P` once `θ, β, γ` are drawn. -/
def proverPolys (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (θ β γ : F) : Polys F m where
  selector := I.selector
  fixed := I.fixed
  advice := P.advice
  inst := inst
  hidden := P.hidden
  known := I.known
  permuted := P.permuted θ
  product := P.products θ β γ

/-- The round-1 polynomials (advice and hidden columns) with the verifier's own. The permuted and
grand-product columns, which come later, are 0: a round-1 expression doesn't read them. -/
def round1Polys (I : Index F) (inst : ℕ → F[X]) (hidden : Fin m → F[X]) (advice : ℕ → F[X]) :
    Polys F m where
  selector := I.selector
  fixed := I.fixed
  advice := advice
  inst := inst
  hidden := hidden
  known := I.known
  permuted := fun _ => 0
  product := fun _ => 0

/-- The round-1 polynomials' values at row `j`, the point `ω^j`. -/
def rowEnv (I : Index F) (inst : ℕ → F[X]) (hidden : Fin m → F[X]) (advice : ℕ → F[X])
    (j : ℕ) : Env F m :=
  (round1Polys I inst hidden advice).env I.omega (I.omega ^ j)

theorem env_eq_proverPolys (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (c : Chal F) :
    env I inst P c =
      (proverPolys I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c)).env I.omega (Chal.x c) :=
  rfl

/-- What the vanishing argument needs of the verifier's polynomials: `ω^n = 1`, and every
polynomial the verifier evaluates itself has degree below `n`. -/
structure Index.Degrees (I : Index F) : Prop where
  omega_pow : I.omega ^ I.n = 1
  selector : ∀ s, (I.selector s).natDegree < I.n
  fixed : ∀ c, (I.fixed c).natDegree < I.n
  known : ∀ k, (I.known k).natDegree < I.n

theorem proverPolys_degLE {I : Index F} {inst : ℕ → F[X]} {P : Prover F m} (θ β γ : F)
    (hI : I.Degrees) (hinst : ∀ c, (inst c).natDegree < I.n) (hP : P.Bounded I.n I.d) :
    (proverPolys I inst P θ β γ).DegLE (I.n - 1) where
  selector s := Nat.le_sub_one_of_lt (hI.selector s)
  fixed c := Nat.le_sub_one_of_lt (hI.fixed c)
  advice c := Nat.le_sub_one_of_lt (hP.2.1 c)
  inst c := Nat.le_sub_one_of_lt (hinst c)
  hidden j := Nat.le_sub_one_of_lt (hP.1 j)
  known k := Nat.le_sub_one_of_lt (hI.known k)
  permuted k := Nat.le_sub_one_of_lt (hP.2.2.1 θ k)
  product k := Nat.le_sub_one_of_lt (hP.2.2.2.1 θ β γ k)

namespace Expr

/-- A constraint as a polynomial in `X`: a query at rotation `r` of the polynomial `p` is
`p(ω^r X)`. -/
def toPoly (ω : F) (Q : Polys F m) : Expr F m → F[X]
  | .const c => C c
  | .selector s => Q.selector s
  | .fixed c r => (Q.fixed c).comp (C (ω ^ r) * X)
  | .advice c r => (Q.advice c).comp (C (ω ^ r) * X)
  | .inst c r => (Q.inst c).comp (C (ω ^ r) * X)
  | .hidden j r => (Q.hidden j).comp (C (ω ^ r) * X)
  | .known k => Q.known k
  | .permuted k r => (Q.permuted k).comp (C (ω ^ r) * X)
  | .product k r => (Q.product k).comp (C (ω ^ r) * X)
  | .neg a => -toPoly ω Q a
  | .add a b => toPoly ω Q a + toPoly ω Q b
  | .mul a b => toPoly ω Q a * toPoly ω Q b
  | .scale a c => toPoly ω Q a * C c

theorem eval_rot (p : F[X]) (ω x : F) (r : ℤ) :
    (p.comp (C (ω ^ r) * X)).eval x = p.eval (x * ω ^ r) := by
  rw [eval_comp, eval_mul, eval_C, eval_X, mul_comm]

/-- The polynomial's value at `x` is what the verifier computes from its evaluations at `x`. -/
theorem eval_toPoly (ω x : F) (Q : Polys F m) :
    ∀ e : Expr F m, (e.toPoly ω Q).eval x = e.eval (Q.env ω x) := by
  intro e
  induction e with
  | const c => simp [toPoly, Expr.eval]
  | selector s => simp [toPoly, Expr.eval, Polys.env]
  | fixed c r => simp only [toPoly, Expr.eval, Polys.env, eval_rot]
  | advice c r => simp only [toPoly, Expr.eval, Polys.env, eval_rot]
  | inst c r => simp only [toPoly, Expr.eval, Polys.env, eval_rot]
  | hidden j r => simp only [toPoly, Expr.eval, Polys.env, eval_rot]
  | known k => simp [toPoly, Expr.eval, Polys.env]
  | permuted k r => simp only [toPoly, Expr.eval, Polys.env, eval_rot]
  | product k r => simp only [toPoly, Expr.eval, Polys.env, eval_rot]
  | neg a ih => simp [toPoly, Expr.eval, ih]
  | add a b iha ihb => simp [toPoly, Expr.eval, iha, ihb]
  | mul a b iha ihb => simp [toPoly, Expr.eval, iha, ihb]
  | scale a c ih => simp [toPoly, Expr.eval, ih]

/-- The degree of a constraint in its leaves: each query and each verifier-known polynomial
counts 1, a constant 0. -/
def mdeg : Expr F m → ℕ
  | .const _ => 0
  | .selector _ => 1
  | .fixed _ _ => 1
  | .advice _ _ => 1
  | .inst _ _ => 1
  | .hidden _ _ => 1
  | .known _ => 1
  | .permuted _ _ => 1
  | .product _ _ => 1
  | .neg a => a.mdeg
  | .add a b => max a.mdeg b.mdeg
  | .mul a b => a.mdeg + b.mdeg
  | .scale a _ => a.mdeg

theorem natDegree_toPoly_le (ω : F) (Q : Polys F m) (D : ℕ) (hQ : Q.DegLE D) :
    ∀ e : Expr F m, (e.toPoly ω Q).natDegree ≤ e.mdeg * D := by
  have hrot : ∀ (p : F[X]) (r : ℤ), p.natDegree ≤ D → (p.comp (C (ω ^ r) * X)).natDegree ≤ D := by
    intro p r hp
    calc (p.comp (C (ω ^ r) * X)).natDegree ≤ p.natDegree * (C (ω ^ r) * X).natDegree :=
          natDegree_comp_le
      _ ≤ D * 1 := Nat.mul_le_mul hp ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ = D := mul_one D
  intro e
  induction e with
  | const c => simp [toPoly, mdeg]
  | selector s => simpa [toPoly, mdeg] using hQ.selector s
  | fixed c r => simpa [toPoly, mdeg] using hrot _ r (hQ.fixed c)
  | advice c r => simpa [toPoly, mdeg] using hrot _ r (hQ.advice c)
  | inst c r => simpa [toPoly, mdeg] using hrot _ r (hQ.inst c)
  | hidden j r => simpa [toPoly, mdeg] using hrot _ r (hQ.hidden j)
  | known k => simpa [toPoly, mdeg] using hQ.known k
  | permuted k r => simpa [toPoly, mdeg] using hrot _ r (hQ.permuted k)
  | product k r => simpa [toPoly, mdeg] using hrot _ r (hQ.product k)
  | neg a ih => simpa [toPoly, mdeg, natDegree_neg] using ih
  | add a b iha ihb =>
    simp only [toPoly, mdeg]
    refine (natDegree_add_le _ _).trans (max_le (iha.trans ?_) (ihb.trans ?_))
    · exact Nat.mul_le_mul_right D (le_max_left _ _)
    · exact Nat.mul_le_mul_right D (le_max_right _ _)
  | mul a b iha ihb =>
    simp only [toPoly, mdeg]
    refine natDegree_mul_le.trans ?_
    rw [add_mul]
    exact Nat.add_le_add iha ihb
  | scale a c ih =>
    simp only [toPoly, mdeg]
    exact (natDegree_mul_C_le _ _).trans ih

/-- `e` reads no permuted or grand-product column, so its value is a function of the round-1
polynomials (and the verifier's). -/
def round1 : Expr F m → Bool
  | .const _ => true
  | .selector _ => true
  | .fixed _ _ => true
  | .advice _ _ => true
  | .inst _ _ => true
  | .hidden _ _ => true
  | .known _ => true
  | .permuted _ _ => false
  | .product _ _ => false
  | .neg a => a.round1
  | .add a b => a.round1 && b.round1
  | .mul a b => a.round1 && b.round1
  | .scale a _ => a.round1

/-- A round-1 expression has the same value under the prover's polynomials and the round-1
polynomials alone. -/
theorem eval_round1 (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (θ β γ ω x : F) :
    ∀ e : Expr F m, e.round1 = true →
      e.eval ((proverPolys I inst P θ β γ).env ω x) =
        e.eval ((round1Polys I inst P.hidden P.advice).env ω x) := by
  intro e
  induction e with
  | permuted k r => intro h; simp [round1] at h
  | product k r => intro h; simp [round1] at h
  | neg a ih => intro h; simp only [round1] at h; simp only [Expr.eval, ih h]
  | add a b iha ihb =>
    intro h
    simp only [round1, Bool.and_eq_true] at h
    simp only [Expr.eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    intro h
    simp only [round1, Bool.and_eq_true] at h
    simp only [Expr.eval, iha h.1, ihb h.2]
  | scale a c ih => intro h; simp only [round1] at h; simp only [Expr.eval, ih h]
  | _ => intro _; rfl

end Expr

/-! ## The folded identity -/

/-- halo2's fold with `y` of polynomials (`acc * y + p`): `∑_i y^{N-1-i} p_i`. -/
def foldPoly (y : F) (ps : List F[X]) : F[X] := ps.foldl (fun acc p => acc * C y + p) 0

theorem eval_foldl_poly (y x : F) : ∀ (ps : List F[X]) (acc : F[X]),
    (ps.foldl (fun acc p => acc * C y + p) acc).eval x =
      (ps.map fun p => p.eval x).foldl (fun a v => a * y + v) (acc.eval x)
  | [], _ => rfl
  | p :: ps, acc => by
    rw [List.foldl_cons, eval_foldl_poly y x ps, List.map_cons, List.foldl_cons, eval_add,
      eval_mul, eval_C]

theorem eval_foldPoly (y x : F) (ps : List F[X]) :
    (foldPoly y ps).eval x = foldY y (ps.map fun p => p.eval x) := by
  rw [foldPoly, eval_foldl_poly, eval_zero, foldY]

theorem natDegree_foldl_poly_le (y : F) (D : ℕ) : ∀ (ps : List F[X]) (acc : F[X]),
    acc.natDegree ≤ D → (∀ p ∈ ps, p.natDegree ≤ D) →
      (ps.foldl (fun acc p => acc * C y + p) acc).natDegree ≤ D
  | [], _, hacc, _ => hacc
  | p :: ps, acc, hacc, hps => by
    rw [List.foldl_cons]
    apply natDegree_foldl_poly_le y D ps
    · exact (natDegree_add_le _ _).trans
        (max_le ((natDegree_mul_C_le _ _).trans hacc) (hps p (by simp)))
    · exact fun q hq => hps q (by simp [hq])

/-- The constraint polynomials `g_i` of `constraints cs θ β γ`. -/
def constraintPolys (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (θ β γ : F) :
    List F[X] :=
  (constraints cs θ β γ).map (Expr.toPoly I.omega (proverPolys I inst P θ β γ))

/-- `E = ∑_i y^{N-1-i} g_i - (X^n - 1) h`. halo2's verifier checks `E(x) = 0`. -/
def vanishingPoly (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m)
    (θ β γ y : F) : F[X] :=
  foldPoly y (constraintPolys cs I inst P θ β γ) - (X ^ I.n - 1) * P.quotient θ β γ y

theorem map_eval_constraintPolys (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m)
    (θ β γ x : F) :
    (constraintPolys cs I inst P θ β γ).map (fun p => p.eval x) =
      (constraints cs θ β γ).map (Expr.eval ((proverPolys I inst P θ β γ).env I.omega x)) := by
  rw [constraintPolys, List.map_map]
  exact List.map_congr_left fun g _ => Expr.eval_toPoly _ _ _ g

theorem eval_vanishingPoly (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m)
    (c : Chal F) :
    (vanishingPoly cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) (Chal.y c)).eval
        (Chal.x c) = vanishingValue cs I inst P c := by
  rw [vanishingPoly, eval_sub, eval_foldPoly, map_eval_constraintPolys, eval_mul, eval_sub,
    eval_pow, eval_X, eval_one, vanishingValue, quotientTerm, env_eq_proverPolys]

/-- halo2's verifier accepts iff `E(x) = 0`. -/
theorem acceptH2_iff (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (c : Chal F) :
    acceptH2 cs I inst P c ↔
      (vanishingPoly cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c) (Chal.y c)).eval
        (Chal.x c) = 0 := by
  rw [eval_vanishingPoly, acceptH2]

/-! ## The constraint list's shape doesn't depend on the challenges -/

omit [Field F] in
theorem mdeg_foldl_compress (θ : F) : ∀ (es : List (Expr F m)) (acc : Expr F m),
    (es.foldl (fun acc e => Expr.add (Expr.scale acc θ) e) acc).mdeg =
      (es.map Expr.mdeg).foldl max acc.mdeg
  | [], _ => rfl
  | e :: es, acc => by
    rw [List.foldl_cons, mdeg_foldl_compress θ es, List.map_cons, List.foldl_cons]
    rfl

theorem mdeg_compress (θ : F) (es : List (Expr F m)) :
    (compress θ es).mdeg = (es.map Expr.mdeg).foldl max 0 :=
  mdeg_foldl_compress θ es _

omit [Field F] in
theorem mdeg_query (c : Col m) : ((Col.query c : Expr F m)).mdeg = 1 := by
  cases c <;> rfl

omit [Field F] in
theorem mdeg_permLeft (β γ : F) : ∀ (o : ℕ) (cols : List (Col m)) (acc : Expr F m),
    (permLeft β γ o cols acc).mdeg = acc.mdeg + cols.length
  | _, [], _ => rfl
  | o, c :: cs, acc => by
    rw [permLeft, mdeg_permLeft β γ (o + 1) cs, List.length_cons]
    simp only [Expr.mdeg, mdeg_query, Expr.sigma]
    omega

theorem mdeg_permRight (β γ δ : F) : ∀ (o : ℕ) (cols : List (Col m)) (acc : Expr F m),
    (permRight β γ δ o cols acc).mdeg = acc.mdeg + cols.length
  | _, [], _ => rfl
  | o, c :: cs, acc => by
    rw [permRight, mdeg_permRight β γ δ (o + 1) cs, List.length_cons]
    simp only [Expr.mdeg, mdeg_query, Expr.xId]
    omega

theorem map_mdeg_permSets (β γ δ : F) : ∀ (s o : ℕ) (sets : List (List (Col m))),
    (permSets β γ δ s o sets).map Expr.mdeg = sets.map fun cols => cols.length + 2
  | _, _, [] => rfl
  | s, o, cols :: rest => by
    rw [permSets, List.map_cons, map_mdeg_permSets β γ δ (s + 1) (o + cols.length) rest,
      List.map_cons]
    congr 1
    simp only [Expr.mdeg, Expr.sub, Expr.active, Expr.one, Expr.lLast, Expr.lBlind, mdeg_permLeft,
      mdeg_permRight, max_self]
    omega

theorem map_mdeg_permConstraints (cs : CS F m) (β γ : F) :
    (permConstraints cs β γ).map Expr.mdeg = (permConstraints cs 0 0).map Expr.mdeg := by
  simp only [permConstraints, List.map_append, map_mdeg_permSets]

theorem map_mdeg_lookupsConstraints (θ β γ : F) : ∀ (k : ℕ) (ls : List (Lookup F m)),
    (lookupsConstraints θ β γ k ls).map Expr.mdeg =
      (lookupsConstraints 0 0 0 k ls).map Expr.mdeg
  | _, [] => rfl
  | k, l :: ls => by
    rw [lookupsConstraints, lookupsConstraints, List.map_append, List.map_append,
      map_mdeg_lookupsConstraints θ β γ (k + 1) ls]
    congr 1
    simp only [lookupConstraints, List.map_cons, List.map_nil, Expr.mdeg, mdeg_compress, Expr.sub,
      Expr.l0, Expr.lLast, Expr.lBlind, Expr.one, Expr.active]

theorem map_mdeg_constraints (cs : CS F m) (θ β γ : F) :
    (constraints cs θ β γ).map Expr.mdeg = (constraints cs 0 0 0).map Expr.mdeg := by
  rw [constraints, constraints, List.map_append, List.map_append, List.map_append,
    List.map_append, map_mdeg_permConstraints cs β γ, map_mdeg_lookupsConstraints θ β γ]

/-- The number of constraints halo2's verifier folds, `N`. -/
def numConstraints (cs : CS F m) : ℕ := (constraints cs 0 0 0).length

/-- The largest `mdeg` of a constraint. -/
def maxDeg (cs : CS F m) : ℕ := ((constraints cs 0 0 0).map Expr.mdeg).foldr max 0

theorem length_constraints (cs : CS F m) (θ β γ : F) :
    (constraints cs θ β γ).length = numConstraints cs := by
  simpa using congrArg List.length (map_mdeg_constraints cs θ β γ)

theorem le_foldr_max : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.foldr max 0
  | [], a, h => by simp at h
  | b :: l, a, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max l a h).trans (le_max_right _ _)

theorem mdeg_le_maxDeg (cs : CS F m) (θ β γ : F) :
    ∀ g ∈ constraints cs θ β γ, g.mdeg ≤ maxDeg cs := by
  intro g hg
  apply le_foldr_max
  rw [← map_mdeg_constraints cs θ β γ]
  exact List.mem_map.2 ⟨g, hg, rfl⟩

/-- The degree bound for `E`: `max (D_max (n - 1)) (n + d n)`. -/
def vanishingDegree (cs : CS F m) (I : Index F) : ℕ := max (maxDeg cs * (I.n - 1)) (I.n + I.d * I.n)

theorem natDegree_vanishingPoly_le (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m)
    (hI : I.Degrees) (hinst : ∀ c, (inst c).natDegree < I.n) (hP : P.Bounded I.n I.d)
    (θ β γ y : F) : (vanishingPoly cs I inst P θ β γ y).natDegree ≤ vanishingDegree cs I := by
  have hQ := proverPolys_degLE θ β γ hI hinst hP
  have hfold : (foldPoly y (constraintPolys cs I inst P θ β γ)).natDegree ≤
      maxDeg cs * (I.n - 1) := by
    apply natDegree_foldl_poly_le
    · simp
    · intro p hp
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
      exact (Expr.natDegree_toPoly_le _ _ _ hQ g).trans
        (Nat.mul_le_mul_right _ (mdeg_le_maxDeg cs θ β γ g hg))
  have hq : ((X ^ I.n - 1 : F[X]) * P.quotient θ β γ y).natDegree ≤ I.n + I.d * I.n := by
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ (hP.2.2.2.2 θ β γ y).le)
    refine (natDegree_sub_le _ _).trans ?_
    simp
  exact (natDegree_sub_le _ _).trans (max_le_max hfold hq)

/-! ## Schwartz–Zippel in `y` -/

theorem foldl_horner_eval (y : F) : ∀ (vs : List F) (acc : F[X]),
    (vs.foldl (fun acc v => acc * X + C v) acc).eval y =
      vs.foldl (fun a v => a * y + v) (acc.eval y)
  | [], _ => rfl
  | v :: vs, acc => by
    rw [List.foldl_cons, foldl_horner_eval y vs, List.foldl_cons, eval_add, eval_mul, eval_X,
      eval_C]

theorem natDegree_foldl_horner_le : ∀ (vs : List F) (acc : F[X]),
    (vs.foldl (fun acc v => acc * X + C v) acc).natDegree ≤ acc.natDegree + vs.length
  | [], acc => by simp
  | v :: vs, acc => by
    rw [List.foldl_cons, List.length_cons]
    refine (natDegree_foldl_horner_le vs _).trans ?_
    have h1 : (acc * X).natDegree ≤ acc.natDegree + 1 :=
      natDegree_mul_le.trans (Nat.add_le_add_left natDegree_X_le _)
    have h2 : (acc * X + C v).natDegree ≤ acc.natDegree + 1 :=
      (natDegree_add_le _ _).trans (max_le h1 (by simp))
    omega

theorem foldl_horner_eq_zero : ∀ (vs : List F) (acc : F[X]),
    vs.foldl (fun acc v => acc * X + C v) acc = 0 → acc = 0 ∧ ∀ v ∈ vs, v = 0
  | [], acc, h => ⟨h, fun v hv => by simp at hv⟩
  | v :: vs, acc, h => by
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := foldl_horner_eq_zero vs _ h
    have hv : v = 0 := by
      have := congrArg (fun p : F[X] => p.coeff 0) h1
      simpa using this
    subst hv
    rw [map_zero, add_zero] at h1
    refine ⟨(mul_eq_zero.1 h1).resolve_right X_ne_zero, fun w hw => ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · rfl
    · exact h2 w hw

/-- `∑_i v_i Y^{N-1-i}` as a polynomial in `Y`. -/
def hornerPoly (vs : List F) : F[X] := vs.foldl (fun acc v => acc * X + C v) 0

theorem natDegree_hornerPoly_le (vs : List F) : (hornerPoly vs).natDegree ≤ vs.length - 1 := by
  cases vs with
  | nil => simp [hornerPoly]
  | cons v vs =>
    have h := natDegree_foldl_horner_le vs (0 * X + C v)
    have h0 : (0 * X + C v : F[X]).natDegree = 0 := by simp
    simp only [hornerPoly, List.foldl_cons, List.length_cons]
    omega

/-- **Schwartz–Zippel for halo2's fold.** Unless every `v_i` is 0, at most `N - 1` values of `y`
make `∑_i y^{N-1-i} v_i` vanish. -/
theorem card_foldY_eq_zero_le [Fintype F] [DecidableEq F] (vs : List F) (h : ∃ v ∈ vs, v ≠ 0) :
    (univ.filter fun y : F => foldY y vs = 0).card ≤ vs.length - 1 := by
  have hp0 : hornerPoly vs ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hne⟩ := h
    exact hne ((foldl_horner_eq_zero vs 0 h0).2 v hv)
  calc (univ.filter fun y : F => foldY y vs = 0).card
      ≤ (univ.filter fun y => (hornerPoly vs).eval y = 0).card := by
        apply card_le_card
        intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy ⊢
        rw [hornerPoly, foldl_horner_eval, eval_zero]
        exact hy
    _ ≤ (hornerPoly vs).natDegree := card_roots_le _ hp0
    _ ≤ vs.length - 1 := natDegree_hornerPoly_le vs

/-! ## The vanishing argument -/

/-- Every constraint of `constraints cs θ β γ` vanishes on the domain `ω^0, …, ω^{n-1}`. -/
def ConstraintsVanish (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m)
    (θ β γ : F) : Prop :=
  ∀ g ∈ constraints cs θ β γ, ∀ j < I.n,
    g.eval ((proverPolys I inst P θ β γ).env I.omega (I.omega ^ j)) = 0

/-- If `E = 0`, the fold vanishes at every row: `(ω^j)^n = 1`. -/
theorem foldY_rows_of_vanishingPoly_eq_zero (cs : CS F m) (I : Index F) (inst : ℕ → F[X])
    (P : Prover F m) (homega : I.omega ^ I.n = 1) (θ β γ y : F)
    (hV : vanishingPoly cs I inst P θ β γ y = 0) (j : ℕ) :
    foldY y ((constraints cs θ β γ).map
      (Expr.eval ((proverPolys I inst P θ β γ).env I.omega (I.omega ^ j)))) = 0 := by
  have hpow : (I.omega ^ j) ^ I.n = 1 := by
    rw [← pow_mul, mul_comm j I.n, pow_mul, homega, one_pow]
  have h0 := congrArg (fun p : F[X] => p.eval (I.omega ^ j)) hV
  simp only [vanishingPoly, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_zero,
    eval_foldPoly, map_eval_constraintPolys, hpow, sub_self, zero_mul, sub_zero] at h0
  exact h0

open Classical in
/-- **The vanishing argument, as a count.** The challenges on which halo2's verifier accepts
although some constraint (gate, permutation or lookup) doesn't vanish on the domain number at
most `|F|^4 (N - 1 + D_E)`: at most `N - 1` values of `y` for each `θ, β, γ`, and at most `D_E`
values of `x` for each `θ, β, γ, y`. -/
theorem card_accept_not_vanish [Fintype F] [DecidableEq F] (cs : CS F m) (I : Index F)
    (inst : ℕ → F[X]) (hI : I.Degrees) (hinst : ∀ c, (inst c).natDegree < I.n)
    (P : Prover F m) (hP : P.Bounded I.n I.d) :
    (univ.filter fun c : Chal F => acceptH2 cs I inst P c ∧
        ¬ ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c)).card ≤
      Fintype.card (((F × F) × F) × F) * (numConstraints cs - 1 + vanishingDegree cs I) := by
  classical
  let V : (((F × F) × F) × F) → F[X] := fun a =>
    vanishingPoly cs I inst P a.1.1.1 a.1.1.2 a.1.2 a.2
  let rows : ((F × F) × F) → ℕ → List F := fun t j =>
    (constraints cs t.1.1 t.1.2 t.2).map
      (Expr.eval ((proverPolys I inst P t.1.1 t.1.2 t.2).env I.omega (I.omega ^ j)))
  -- An accepted challenge with a failing constraint: `E ≠ 0` and `x` is a root of `E`, or
  -- `E = 0` and `y` makes the fold vanish at every row.
  have hsub : (univ.filter fun c : Chal F => acceptH2 cs I inst P c ∧
        ¬ ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c)) ⊆
      (univ.filter fun c : Chal F => V c.1 ≠ 0 ∧ (V c.1).eval c.2 = 0) ∪
        univ.filter fun c : Chal F => ¬ ConstraintsVanish cs I inst P c.1.1.1.1 c.1.1.1.2 c.1.1.2 ∧
          ∀ j : ℕ, foldY c.1.2 (rows c.1.1 j) = 0 := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    obtain ⟨hacc, hnv⟩ := hc
    rw [acceptH2_iff] at hacc
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases hV : V c.1 = 0
    · exact Or.inr ⟨hnv, fun j =>
        foldY_rows_of_vanishingPoly_eq_zero cs I inst P hI.omega_pow _ _ _ _ hV j⟩
    · exact Or.inl ⟨hV, hacc⟩
  -- `x`: for each `θ, β, γ, y`, at most `deg E` roots.
  have h1 : (univ.filter fun c : Chal F => V c.1 ≠ 0 ∧ (V c.1).eval c.2 = 0).card ≤
      Fintype.card (((F × F) × F) × F) * vanishingDegree cs I := by
    apply card_filter_prod_le (fun c : Chal F => V c.1 ≠ 0 ∧ (V c.1).eval c.2 = 0)
    intro a
    by_cases hV : V a = 0
    · simp [hV]
    · calc (univ.filter fun x : F => V a ≠ 0 ∧ (V a).eval x = 0).card
          ≤ (univ.filter fun x : F => (V a).eval x = 0).card := by
            apply card_le_card
            intro x hx
            simp only [mem_filter, mem_univ, true_and] at hx ⊢
            exact hx.2
        _ ≤ (V a).natDegree := card_roots_le _ hV
        _ ≤ vanishingDegree cs I := natDegree_vanishingPoly_le cs I inst P hI hinst hP _ _ _ _
  -- `y`: for each `θ, β, γ` with a failing constraint at row `j`, at most `N - 1` values.
  have h2 : (univ.filter fun c : Chal F =>
        ¬ ConstraintsVanish cs I inst P c.1.1.1.1 c.1.1.1.2 c.1.1.2 ∧
          ∀ j : ℕ, foldY c.1.2 (rows c.1.1 j) = 0).card ≤
      Fintype.card (((F × F) × F) × F) * (numConstraints cs - 1) := by
    rw [card_filter_fst _ (fun a : ((F × F) × F) × F =>
      ¬ ConstraintsVanish cs I inst P a.1.1.1 a.1.1.2 a.1.2 ∧
        ∀ j : ℕ, foldY a.2 (rows a.1 j) = 0) (fun a b => Iff.rfl)]
    have hfib : ∀ t : (F × F) × F, (univ.filter fun y : F =>
        ¬ ConstraintsVanish cs I inst P (t, y).1.1.1 (t, y).1.1.2 (t, y).1.2 ∧
          ∀ j : ℕ, foldY (t, y).2 (rows (t, y).1 j) = 0).card ≤ numConstraints cs - 1 := by
      intro t
      by_cases hcv : ConstraintsVanish cs I inst P t.1.1 t.1.2 t.2
      · simp [hcv]
      · have hcv' := hcv
        simp only [ConstraintsVanish] at hcv'
        push Not at hcv'
        obtain ⟨g, hg, j, -, hne⟩ := hcv'
        calc (univ.filter fun y : F =>
                ¬ ConstraintsVanish cs I inst P (t, y).1.1.1 (t, y).1.1.2 (t, y).1.2 ∧
                  ∀ j : ℕ, foldY (t, y).2 (rows (t, y).1 j) = 0).card
            ≤ (univ.filter fun y : F => foldY y (rows t j) = 0).card := by
              apply card_le_card
              intro y hy
              simp only [mem_filter, mem_univ, true_and] at hy ⊢
              exact hy.2 j
          _ ≤ (rows t j).length - 1 :=
              card_foldY_eq_zero_le _ ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, hne⟩
          _ = numConstraints cs - 1 := by simp [rows, length_constraints]
    calc (univ.filter fun a : ((F × F) × F) × F =>
            ¬ ConstraintsVanish cs I inst P a.1.1.1 a.1.1.2 a.1.2 ∧
              ∀ j : ℕ, foldY a.2 (rows a.1 j) = 0).card * Fintype.card F
        ≤ Fintype.card ((F × F) × F) * (numConstraints cs - 1) * Fintype.card F :=
          Nat.mul_le_mul_right _ (card_filter_prod_le _ _ hfib)
      _ = Fintype.card (((F × F) × F) × F) * (numConstraints cs - 1) := by
          rw [Fintype.card_prod ((F × F) × F) F]
          ring
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ Fintype.card (((F × F) × F) × F) * vanishingDegree cs I +
          Fintype.card (((F × F) × F) × F) * (numConstraints cs - 1) := Nat.add_le_add h1 h2
    _ = Fintype.card (((F × F) × F) × F) * (numConstraints cs - 1 + vanishingDegree cs I) := by
        ring

/-- The vanishing argument's error, `(N - 1 + D_E) / |F|`. -/
def vanishingError [Fintype F] (cs : CS F m) (I : Index F) : ℝ :=
  ((numConstraints cs - 1 + vanishingDegree cs I : ℕ) : ℝ) / Fintype.card F

/-- A count `≤ |F|^4 B` is a fraction `B / |F|` of the challenges. -/
theorem card_le_frac [Fintype F] (s : ℕ) (B : ℕ)
    (h : s ≤ Fintype.card (((F × F) × F) × F) * B) :
    (s : ℝ) ≤ (B : ℝ) / Fintype.card F * Fintype.card (Chal F) := by
  have hF : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have hc : (Fintype.card (Chal F) : ℝ) = Fintype.card (((F × F) × F) × F) * Fintype.card F := by
    rw [Fintype.card_prod (((F × F) × F) × F) F]
    push_cast
    ring
  rw [hc, div_mul_eq_mul_div, le_div_iff₀ hF]
  calc (s : ℝ) * Fintype.card F ≤ (Fintype.card (((F × F) × F) × F) * B : ℕ) * Fintype.card F :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h) hF.le
    _ = B * (Fintype.card (((F × F) × F) × F) * Fintype.card F) := by push_cast; ring

open Classical in
/-- **The vanishing argument.** For every bounded prover, the challenges on which halo2's verifier
accepts although some constraint doesn't vanish on the domain are at most a
`(N - 1 + D_E) / |F|` fraction of all challenges. -/
theorem vanishing_sound [Fintype F] [DecidableEq F] (cs : CS F m) (I : Index F)
    (inst : ℕ → F[X]) (hI : I.Degrees) (hinst : ∀ c, (inst c).natDegree < I.n)
    (P : Prover F m) (hP : P.Bounded I.n I.d) :
    ((univ.filter fun c : Chal F => acceptH2 cs I inst P c ∧
        ¬ ConstraintsVanish cs I inst P (Chal.theta c) (Chal.beta c) (Chal.gamma c)).card : ℝ) ≤
      vanishingError cs I * Fintype.card (Chal F) :=
  card_le_frac _ _ (card_accept_not_vanish cs I inst hI hinst P hP)

/-! ## The gates -/

/-- **halo2's relation, gate part**: every gate vanishes on every row of the domain, for the
round-1 polynomials. -/
def GatesHold (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (hidden : Fin m → F[X])
    (advice : ℕ → F[X]) : Prop :=
  ∀ g ∈ cs.gates, ∀ j < I.n, g.eval (rowEnv I inst hidden advice j) = 0

theorem gatesHold_of_vanish (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m)
    (hg : ∀ g ∈ cs.gates, g.round1 = true) (θ β γ : F)
    (h : ConstraintsVanish cs I inst P θ β γ) : GatesHold cs I inst P.hidden P.advice := by
  intro g hgm j hj
  rw [rowEnv, ← Expr.eval_round1 I inst P θ β γ _ _ g (hg g hgm)]
  exact h g (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl hgm)))) j hj

open Classical in
/-- **The gates, from the vanishing argument.** If every gate reads only round-1 columns, the
challenges on which halo2's verifier accepts although some gate fails on some row of the domain
are at most a `(N - 1 + D_E) / |F|` fraction. -/
theorem gates_sound [Fintype F] [DecidableEq F] (cs : CS F m) (I : Index F)
    (inst : ℕ → F[X]) (hI : I.Degrees) (hinst : ∀ c, (inst c).natDegree < I.n)
    (hg : ∀ g ∈ cs.gates, g.round1 = true) (P : Prover F m) (hP : P.Bounded I.n I.d) :
    ((univ.filter fun c : Chal F => acceptH2 cs I inst P c ∧
        ¬ GatesHold cs I inst P.hidden P.advice).card : ℝ) ≤
      vanishingError cs I * Fintype.card (Chal F) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (vanishing_sound cs I inst hI hinst P hP)
  intro c hc
  simp only [mem_filter, mem_univ, true_and] at hc ⊢
  exact ⟨hc.1, fun hv => hc.2 (gatesHold_of_vanish cs I inst P hg _ _ _ hv)⟩

end DeltaLean
