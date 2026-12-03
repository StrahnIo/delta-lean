import DeltaLean.ZK.ProgramHiding

/-!
# Zero knowledge, part 5: the fork's proof

The shape of one proof of the fork, built from a constraint system `cs` (`CS`) with `nA` advice
columns, and the program-hiding theorem for it.

**Blinded polynomials** (`Poly`), their rotations (`forkRots`) and blinding rows (`forkBlind`),
for `t` blinding factors:

| polynomial | rotations of `x` | blinding rows | round |
|---|---|---|---|
| advice column `c` | its queries `CS.advRots cs c` | last `t + 1` (`prover.rs`) | 0 |
| lookup `k`'s permuted input | `0, -1` | last `t + 1` (`lookup/prover.rs`, `permute_expression_pair`) | 1 |
| lookup `k`'s permuted table | `0` | last `t + 1` (same) | 1 |
| lookup `k`'s product | `0, 1` | last `t` (`commit_product`) | 2 |
| permutation set `s`'s product | `0, 1`, and `lastRot` unless `s` is the last set | last `t` (`permutation/prover.rs`) | 2 |

Each is also revealed at `x₃` by the multiopen argument. The other rows of a polynomial are
computed from earlier rounds, blinding rows included: a lookup input that reads an advice column
at rotation `+1` reads its first blinding row on the last usable row, so the permuted columns and
the lookup products depend on the advice columns' blinding values. The data allow this.

**halo2's rule** (`forkShape_enough`, used in `forkShape_hides`): with `t` at least the number
of queries of every advice column and at least 4, every blinded polynomial has at least as many
blinding rows as points at which it is revealed. halo2's `t = max(3, max advice queries) + 2` (`blinding_factors()`) is
such a `t` (`blindingFactors_ok`): advice columns have two rows to spare, the others at least
one.

**Commitments** (`ComIdx`): Δ (one per hidden column), the property quotients, every blinded
polynomial, `random_poly`, the quotient's pieces and the multiopen's `q'`, each with a fresh
blind. **Multiopen**: point sets are sets of points; each polynomial is in the set of its points,
`r` and `random_poly` in `{x}`, with `random_poly` the last query (coefficient `1`;
`vanishing/prover.rs`, `open`, and the order of the queries in `prover.rs`). The other
coefficients (powers of `x₁` in the fork) are arbitrary here.

**The prover** (`ForkData`, `ForkKey`): the data are the other rows of every blinded polynomial
(as functions of earlier rounds' blinding values), the hidden columns `f_j`, the property
quotients and the quotient's pieces (as functions of the blinding values). `r` is `honestR` with
the linear form's coefficients computed from the evaluations in the proof (`ForkKey.lin`), and
`q'` is a public function of the `q_S` (`ForkKey.qprime`).

**Theorems**: `fork_translation`, `fork_programHiding`, `fork_simulator`, under the conditions
`ω` primitive, `t + 1 ≤ n`, `x` and `x₃` outside the domain, `x ≠ x₃`; and
`card_bad_challenges`: at most a `(2n + 1)/|F|` fraction of the pairs `(x, x₃)` fails them.
-/

open Finset Polynomial

noncomputable section

namespace DeltaLean

variable {F : Type*} [Field F] {m : ℕ}

/-- The rotations at which an expression queries advice column `c` (its `advice c r` leaves). -/
def Expr.advRots (c : ℕ) : Expr F m → Finset ℤ
  | .advice c' r => if c' = c then {r} else ∅
  | .neg a => a.advRots c
  | .add a b => a.advRots c ∪ b.advRots c
  | .mul a b => a.advRots c ∪ b.advRots c
  | .scale a _ => a.advRots c
  | _ => ∅

/-- Whether a permutation column is advice column `c`. -/
def Col.isAdvice (c : ℕ) : Col m → Bool
  | .advice c' => decide (c' = c)
  | _ => false

/-- halo2's queries of advice column `c` (`advice_queries`): the `advice c r` leaves of the gates
and of the lookups' input and table expressions, and rotation `0` if the column is in the
permutation (`enable_equality` queries it at the current row). -/
def CS.advRots (cs : CS F m) (c : ℕ) : Finset ℤ :=
  ((cs.gates.map (Expr.advRots c)).foldr (· ∪ ·) ∅ ∪
    (cs.lookups.map fun l =>
      ((l.inputs ++ l.table).map (Expr.advRots c)).foldr (· ∪ ·) ∅).foldr (· ∪ ·) ∅) ∪
    if cs.perm.any (fun s => s.any (Col.isAdvice c)) then {0} else ∅

namespace ZK

/-! ### The blinded polynomials and their blinding rows -/

/-- The blinded polynomials of one proof: the advice columns, each lookup's permuted input,
permuted table and product, and each permutation set's product. -/
inductive Poly (nA nL nP : ℕ)
  | advice (c : Fin nA)
  | pin (k : Fin nL)
  | ptab (k : Fin nL)
  | lprod (k : Fin nL)
  | pprod (s : Fin nP)
  deriving DecidableEq, Fintype

/-- The blinded polynomials of a proof for `cs` with `nA` advice columns. -/
abbrev FPoly (cs : CS F m) (nA : ℕ) := Poly nA cs.lookups.length cs.perm.length

/-- The most queries of one advice column (`num_advice_queries`). -/
def maxAdvQueries (cs : CS F m) (nA : ℕ) : ℕ := univ.sup fun c : Fin nA => (cs.advRots c).card

/-- halo2's `blinding_factors()`: `max(3, the most queries of one advice column) + 2` (one for
`x₃`, one for safety). -/
def blindingFactors (cs : CS F m) (nA : ℕ) : ℕ := max 3 (maxAdvQueries cs nA) + 2

omit [Field F] in
/-- halo2's `t` is at least the number of queries of every advice column, and at least 4. -/
theorem blindingFactors_ok (cs : CS F m) (nA : ℕ) :
    maxAdvQueries cs nA ≤ blindingFactors cs nA ∧ 4 ≤ blindingFactors cs nA := by
  unfold blindingFactors
  omega

/-- The last `k` rows of the domain. -/
def lastRows (n k : ℕ) : Finset (Fin n) := univ.filter fun i => n - k ≤ (i : ℕ)

theorem card_lastRows {n k : ℕ} (h : k ≤ n) : (lastRows n k).card = k := by
  have hmap : (lastRows n k).map Fin.valEmbedding = Finset.Ico (n - k) n := by
    ext j
    simp only [lastRows, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
      mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨j, h2⟩, h1, rfl⟩
  rw [← card_map Fin.valEmbedding, hmap, Nat.card_Ico]
  omega

variable {nA nL nP : ℕ}

/-- The blinding rows, for `t` blinding factors: the last `t + 1` rows of the advice and permuted
columns, the last `t` rows of the products. -/
def forkBlind (n t : ℕ) : Poly nA nL nP → Finset (Fin n)
  | .advice _ => lastRows n (t + 1)
  | .pin _ => lastRows n (t + 1)
  | .ptab _ => lastRows n (t + 1)
  | .lprod _ => lastRows n t
  | .pprod _ => lastRows n t

/-- The rotations of `x` at which each blinded polynomial is opened. -/
def forkRots (cs : CS F m) : Poly nA nL nP → Finset ℤ
  | .advice c => cs.advRots c
  | .pin _ => {0, -1}
  | .ptab _ => {0}
  | .lprod _ => {0, 1}
  | .pprod s => if (s : ℕ) + 1 < nP then {0, 1, cs.lastRot} else {0, 1}

/-- The round in which each blinded polynomial is committed: advice, then (after `θ`) the
permuted columns, then (after `β`, `γ`) the products. -/
def forkRank : Poly nA nL nP → ℕ
  | .advice _ => 0
  | .pin _ => 1
  | .ptab _ => 1
  | .lprod _ => 2
  | .pprod _ => 2

/-! ### The shape -/

/-- The public parameters of one proof besides the constraint system: the domain generator, the
challenges `x` and `x₃`, the public polynomials with their point sets, and the multiopen's
coefficients of the blinded polynomials, the public polynomials and `r` in their point sets. -/
structure ForkParams (F : Type*) [Field F] (P ιP : Type*) where
  ω : F
  x : F
  x₃ : F
  pub : ιP → F[X]
  pubPts : ιP → Finset F
  coef : P → F
  pcoef : ιP → F
  cr : F

/-- The fork's proof shape for `cs`, `nA` advice columns, domain size `n` and `t` blinding
factors. -/
def forkShape [DecidableEq F] (cs : CS F m) (nA n t : ℕ) {ιP : Type*}
    (fp : ForkParams F (FPoly cs nA) ιP) : Shape F n (FPoly cs nA) ιP (Finset F) where
  ω := fp.ω
  x := fp.x
  x₃ := fp.x₃
  rk := forkRank
  blind := forkBlind n t
  pts i := (forkRots cs i).image fun r => fp.x * fp.ω ^ r
  pub := fp.pub
  cB s i := if (forkRots cs i).image (fun r => fp.x * fp.ω ^ r) = s then fp.coef i else 0
  cP s j := if fp.pubPts j = s then fp.pcoef j else 0
  cR s := if s = {fp.x} then fp.cr else 0
  cRP s := if s = {fp.x} then 1 else 0
  sr := {fp.x}

omit [Field F] in
/-- The rotations of each blinded polynomial: at most the advice column's queries, 2, 1, 2 and 3. -/
theorem card_forkRots_le (cs : CS F m) (i : FPoly cs nA) :
    (forkRots cs i).card ≤ match i with
      | .advice c => (cs.advRots c).card
      | .pin _ => 2
      | .ptab _ => 1
      | .lprod _ => 2
      | .pprod _ => 3 := by
  cases i with
  | advice c => exact le_rfl
  | pin k => exact (card_insert_le _ _).trans (by simp)
  | ptab k => simp [forkRots]
  | lprod k => exact (card_insert_le _ _).trans (by simp)
  | pprod s =>
    simp only [forkRots]
    split_ifs
    · exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
        (by simp)) 1)
    · exact (card_insert_le _ _).trans (by simp)

/-- **halo2's rule.** If `t` is at least the number of queries of every advice column and at least
4, and the domain has at least `t + 1` rows, every blinded polynomial has at least as many
blinding rows as points at which it is revealed, `x₃` included. -/
theorem forkShape_enough [DecidableEq F] (cs : CS F m) (nA n t : ℕ) {ιP : Type*}
    (fp : ForkParams F (FPoly cs nA) ιP) (ht : maxAdvQueries cs nA ≤ t) (ht4 : 4 ≤ t)
    (hn : t + 1 ≤ n) (i : FPoly cs nA) :
    ((forkShape cs nA n t fp).revealed i).card ≤ ((forkShape cs nA n t fp).blind i).card := by
  have h1 : ((forkShape cs nA n t fp).revealed i).card ≤ (forkRots cs i).card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  have h2 := card_forkRots_le cs i
  refine h1.trans ?_
  cases i with
  | advice c =>
    have hc : (cs.advRots c).card ≤ maxAdvQueries cs nA :=
      Finset.le_sup (f := fun c : Fin nA => (cs.advRots c).card) (mem_univ c)
    simp only [forkShape, forkBlind, card_lastRows hn]
    simp only at h2
    omega
  | pin k =>
    simp only [forkShape, forkBlind, card_lastRows hn]
    simp only at h2
    omega
  | ptab k =>
    simp only [forkShape, forkBlind, card_lastRows hn]
    simp only at h2
    omega
  | lprod k =>
    simp only [forkShape, forkBlind, card_lastRows (by omega : t ≤ n)]
    simp only at h2
    omega
  | pprod s =>
    simp only [forkShape, forkBlind, card_lastRows (by omega : t ≤ n)]
    simp only at h2
    omega

/-- Every point at which a blinded polynomial is revealed is outside the domain when `x` and
`x₃` are: `(x ω^r)^n = x^n`. -/
theorem forkShape_outside [DecidableEq F] (cs : CS F m) (nA n t : ℕ) {ιP : Type*}
    (fp : ForkParams F (FPoly cs nA) ιP) (hω : IsPrimitiveRoot fp.ω n) (hx : fp.x ^ n ≠ 1)
    (hx₃ : fp.x₃ ^ n ≠ 1) (i : FPoly cs nA) :
    ∀ z ∈ (forkShape cs nA n t fp).revealed i, z ^ n ≠ 1 := by
  intro z hz
  simp only [Shape.revealed, forkShape, mem_insert, mem_image] at hz
  rcases hz with rfl | ⟨r, _, rfl⟩
  · exact hx₃
  · have hωr : (fp.ω ^ r) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
    rwa [mul_pow, hωr, mul_one]

/-- **The fork's shape hides the data**, for any `t` that is at least the number of queries of
every advice column and at least 4, under the conditions on the challenges: `x` and `x₃`
outside the domain and `x ≠ x₃`. -/
theorem forkShape_hides [DecidableEq F] (cs : CS F m) (nA n t : ℕ) {ιP : Type*}
    (fp : ForkParams F (FPoly cs nA) ιP) (hω : IsPrimitiveRoot fp.ω n)
    (ht : maxAdvQueries cs nA ≤ t) (ht4 : 4 ≤ t) (hn : t + 1 ≤ n) (hx : fp.x ^ n ≠ 1)
    (hx₃ : fp.x₃ ^ n ≠ 1) (hxx : fp.x ≠ fp.x₃) : (forkShape cs nA n t fp).Hides where
  domain := hω
  outside := forkShape_outside cs nA n t fp hω hx hx₃
  enough := forkShape_enough cs nA n t fp ht ht4 hn
  x_ne_x₃ := hxx
  two_le := by omega
  mask := by simp [forkShape]
  only s hs := by
    simp only [forkShape] at hs ⊢
    simp [hs]

/-! ### The prover -/

/-- The commitments of one proof: Δ (one per hidden column), the property quotients, the blinded
polynomials, `random_poly`, the quotient's pieces and the multiopen's `q'`. -/
inductive ComIdx (m K nh nA nL nP : ℕ)
  | delta (j : Fin m)
  | quot (k : Fin K)
  | blinded (i : Poly nA nL nP)
  | rp
  | h (t : Fin nh)
  | qprime
  deriving DecidableEq, Fintype

variable {n : ℕ} {ιP ιS : Type*}

/-- The public functions of the fork's prover, for `m` hidden columns and `K` properties:
* `lin`: the coefficients `c_j` of the folded linear form, computed from the evaluations in the
  proof (`fixed_forms`, `evaluate_form` and the fold of `verify_linearized`, which the prover
  repeats);
* `w`, `lam`, `z`: property `k`'s weight `γ_p^{k+1}`, coefficients `λ_{k,j}` and `Z_{S_k}(x)`;
* `qprime`: the multiopen's `q'` as a function of the `q_S` (`poly/multiopen/prover.rs`). -/
structure ForkKey (S : Shape F n (Poly nA nL nP) ιP ιS) (m K : ℕ) where
  lin : ((i : Poly nA nL nP) → S.pts i → F) → Fin m → F
  w : Fin K → F
  lam : Fin K → Fin m → F
  z : Fin K → F
  qprime : (ιS → F[X]) → F[X]

/-- The fork prover's data: the other rows of every blinded polynomial (from the blinding values
of earlier rounds), the hidden columns (the program), the property quotients and the quotient's
pieces (from all blinding values). -/
structure ForkData (S : Shape F n (Poly nA nL nP) ιP ιS) (m K nh : ℕ) where
  rows : (i : Poly nA nL nP) → S.Earlier i → Fin n → F
  hidden : Fin m → F[X]
  quot : Fin K → F[X]
  hpieces : S.Blinding → Fin nh → F[X]

namespace ForkData

variable {S : Shape F n (Poly nA nL nP) ιP ιS} {K nh : ℕ}

/-- The all-zero data: no program, no witness. -/
instance : Zero (ForkData S m K nh) := ⟨⟨fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ _ => 0⟩⟩

/-- The evaluations of the blinded polynomials in the proof. -/
def evals (fd : ForkData S m K nh) (β : S.Blinding) : (i : Poly nA nL nP) → S.pts i → F :=
  fun i z => (colOf S fd.rows β i).eval (z : F)

/-- The fork's `r` (`honestR`), with the linear form's coefficients computed from the
evaluations. -/
def r (key : ForkKey S m K) (fd : ForkData S m K nh) (β : S.Blinding) : F[X] :=
  honestR S.x n (key.lin (fd.evals β)) fd.hidden (hCombined S.x n (fd.hpieces β)) key.w key.lam
    key.z fd.quot

variable [Fintype ιP]

/-- The fork prover as data for the abstract view. -/
def toData (key : ForkKey S m K) (fd : ForkData S m K nh) :
    Data S (ComIdx m K nh nA nL nP) where
  rows := fd.rows
  r := fd.r key
  com c β a := match c with
    | .delta j => fd.hidden j
    | .quot k => fd.quot k
    | .blinded i => colOf S fd.rows β i
    | .rp => finPoly a
    | .h t => fd.hpieces β t
    | .qprime => key.qprime fun s => qOf S fd.rows (fd.r key β) β a s

end ForkData

/-- The verifier's view of a proof of the fork. -/
def forkView [Fintype ιP] {S : Shape F n (Poly nA nL nP) ιP ιS} {K nh : ℕ} {G : Type*}
    [AddCommGroup G] [Module F G] (g : ℕ → G) (W : G) (key : ForkKey S m K)
    (fd : ForkData S m K nh) (ρ : Rand S (ComIdx m K nh nA nL nP)) :
    View S (ComIdx m K nh nA nL nP) G :=
  view S g W (fd.toData key) ρ

/-! ### Program hiding for the fork -/

variable [DecidableEq F] {G : Type*} [AddCommGroup G] [Module F G] {K nh : ℕ}

/-- **Translation for the fork.** With halo2's `t`, for `ω` a primitive `n`-th root of unity,
`t + 1 ≤ n`, `x` and `x₃` outside the domain and `x ≠ x₃`: for any two data (programs, witnesses,
quotients) there is a bijection of the randomness that maps the view of one to the view of the
other. -/
theorem fork_translation [Fintype F] [Fintype ιP] (cs : CS F m) (nA : ℕ)
    (fp : ForkParams F (FPoly cs nA) ιP) (hω : IsPrimitiveRoot fp.ω n)
    (hn : blindingFactors cs nA + 1 ≤ n) (hx : fp.x ^ n ≠ 1) (hx₃ : fp.x₃ ^ n ≠ 1)
    (hxx : fp.x ≠ fp.x₃) (key : ForkKey (forkShape cs nA n (blindingFactors cs nA) fp) m K)
    (g : ℕ → G) {W : G} (hW : Function.Bijective fun b : F => b • W)
    (fd fd' : ForkData (forkShape cs nA n (blindingFactors cs nA) fp) m K nh) :
    ∃ T : Rand (forkShape cs nA n (blindingFactors cs nA) fp)
        (ComIdx m K nh nA cs.lookups.length cs.perm.length) ≃
      Rand (forkShape cs nA n (blindingFactors cs nA) fp)
        (ComIdx m K nh nA cs.lookups.length cs.perm.length),
      ∀ ρ, forkView g W key fd' (T ρ) = forkView g W key fd ρ :=
  translation _ (forkShape_hides cs nA n _ fp hω (blindingFactors_ok cs nA).1
    (blindingFactors_ok cs nA).2 hn hx hx₃ hxx) g hW (fd.toData key) (fd'.toData key)

open Classical in
/-- **Program hiding for the fork.** Under the same conditions, the view of a proof has the same
distribution for any two data: every view is produced by as many random tapes. -/
theorem fork_programHiding [Fintype F] [Fintype ιP] (cs : CS F m) (nA : ℕ)
    (fp : ForkParams F (FPoly cs nA) ιP) (hω : IsPrimitiveRoot fp.ω n)
    (hn : blindingFactors cs nA + 1 ≤ n) (hx : fp.x ^ n ≠ 1) (hx₃ : fp.x₃ ^ n ≠ 1)
    (hxx : fp.x ≠ fp.x₃) (key : ForkKey (forkShape cs nA n (blindingFactors cs nA) fp) m K)
    (g : ℕ → G) {W : G} (hW : Function.Bijective fun b : F => b • W)
    (fd fd' : ForkData (forkShape cs nA n (blindingFactors cs nA) fp) m K nh)
    (v : View (forkShape cs nA n (blindingFactors cs nA) fp)
      (ComIdx m K nh nA cs.lookups.length cs.perm.length) G) :
    (univ.filter fun ρ => forkView g W key fd ρ = v).card =
      (univ.filter fun ρ => forkView g W key fd' ρ = v).card :=
  programHiding _ (forkShape_hides cs nA n _ fp hω (blindingFactors_ok cs nA).1
    (blindingFactors_ok cs nA).2 hn hx hx₃ hxx) g hW (fd.toData key) (fd'.toData key) v

open Classical in
/-- **The fork's simulator** is the honest prover run on the all-zero data: no program, no
witness. -/
theorem fork_simulator [Fintype F] [Fintype ιP] (cs : CS F m) (nA : ℕ)
    (fp : ForkParams F (FPoly cs nA) ιP) (hω : IsPrimitiveRoot fp.ω n)
    (hn : blindingFactors cs nA + 1 ≤ n) (hx : fp.x ^ n ≠ 1) (hx₃ : fp.x₃ ^ n ≠ 1)
    (hxx : fp.x ≠ fp.x₃) (key : ForkKey (forkShape cs nA n (blindingFactors cs nA) fp) m K)
    (g : ℕ → G) {W : G} (hW : Function.Bijective fun b : F => b • W)
    (fd : ForkData (forkShape cs nA n (blindingFactors cs nA) fp) m K nh)
    (v : View (forkShape cs nA n (blindingFactors cs nA) fp)
      (ComIdx m K nh nA cs.lookups.length cs.perm.length) G) :
    (univ.filter fun ρ => forkView g W key fd ρ = v).card =
      (univ.filter fun ρ => forkView g W key 0 ρ = v).card :=
  fork_programHiding cs nA fp hω hn hx hx₃ hxx key g hW fd 0 v

/-! ### The conditions on the challenges fail rarely -/

/-- At most `n` elements of `F` are `n`-th roots of unity. -/
theorem card_pow_eq_one_le [Fintype F] {n : ℕ} (hn : 0 < n) :
    (univ.filter fun a : F => a ^ n = 1).card ≤ n := by
  obtain ⟨p, hp⟩ : ∃ p : F[X], p = X ^ n - C 1 := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := hp ▸ X_pow_sub_C_ne_zero hn (1 : F)
  have hdeg : p.natDegree = n := hp ▸ natDegree_X_pow_sub_C
  calc (univ.filter fun a : F => a ^ n = 1).card
      ≤ (univ.filter fun a : F => p.eval a = 0).card := by
        apply card_le_card
        intro a ha
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        rw [hp, eval_sub, eval_pow, eval_X, eval_C, ha, sub_self]
    _ ≤ p.natDegree := card_roots_le p hp0
    _ = n := hdeg

/-- **The conditions fail rarely.** At most `(2n + 1) |F|` of the `|F|²` pairs `(x, x₃)` have
`x` or `x₃` in the domain, or `x = x₃`: the conditions of `fork_programHiding` fail with
probability at most `(2n + 1)/|F|`. -/
theorem card_bad_challenges [Fintype F] {n : ℕ} (hn : 0 < n) :
    (univ.filter fun p : F × F => p.1 ^ n = 1 ∨ p.2 ^ n = 1 ∨ p.1 = p.2).card ≤
      (2 * n + 1) * Fintype.card F := by
  have hA : (univ.filter fun p : F × F => p.1 ^ n = 1).card ≤ n * Fintype.card F := by
    rw [card_filter_fst _ (fun a : F => a ^ n = 1) (fun _ _ => Iff.rfl)]
    exact Nat.mul_le_mul_right _ (card_pow_eq_one_le hn)
  have hB : (univ.filter fun p : F × F => p.2 ^ n = 1).card ≤ n * Fintype.card F := by
    rw [card_filter_eq_sum_fiber]
    calc ∑ a : F, (univ.filter fun b : F => b ^ n = 1).card ≤ ∑ _a : F, n :=
          sum_le_sum fun a _ => card_pow_eq_one_le hn
      _ = n * Fintype.card F := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  have hC : (univ.filter fun p : F × F => p.1 = p.2).card = Fintype.card F := by
    rw [card_filter_eq_sum_fiber]
    calc ∑ a : F, (univ.filter fun b : F => a = b).card = ∑ _a : F, 1 := by
          refine sum_congr rfl fun a _ => ?_
          rw [filter_eq univ a, if_pos (mem_univ a), card_singleton]
      _ = Fintype.card F := by simp
  calc (univ.filter fun p : F × F => p.1 ^ n = 1 ∨ p.2 ^ n = 1 ∨ p.1 = p.2).card
      ≤ ((univ.filter fun p : F × F => p.1 ^ n = 1) ∪
          ((univ.filter fun p : F × F => p.2 ^ n = 1) ∪
            univ.filter fun p : F × F => p.1 = p.2)).card := by
        apply card_le_card
        intro p hp
        simp only [mem_filter, mem_univ, true_and, mem_union] at hp ⊢
        exact hp
    _ ≤ n * Fintype.card F + (n * Fintype.card F + Fintype.card F) :=
        (card_union_le _ _).trans (Nat.add_le_add hA ((card_union_le _ _).trans
          (Nat.add_le_add hB hC.le)))
    _ = (2 * n + 1) * Fintype.card F := by ring

end ZK
end DeltaLean
