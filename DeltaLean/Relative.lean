import DeltaLean.Halo2

/-!
# The fork's PIOP is exactly as sound as halo2's

We view halo2 as a polynomial IOP (as the paper's appendix does) and model one proof of it:

* round 1: the prover sends the advice polynomials; **in halo2 with the hidden columns as
  advice (`halo2'` below) the hidden columns are advice polynomials of this round**, and in the
  fork they are Δ, sent just before (no challenge comes between);
* challenge `θ`; the lookups' permuted columns;
* challenges `β`, `γ`; the grand products;
* challenge `y`; the quotient `h`;
* challenge `x`; the verifier queries the polynomials at `x ω^r` and checks.

halo2's verifier checks the vanishing identity `∑_i y^i g_i(x) = (x^n - 1) h(x)` (`acceptH2`;
real halo2 divides by `x^n - 1` and so also rejects `x` in the domain, which only helps it).
The fork's verifier never queries a hidden column: it computes the folded linear form
`K + ∑_j c_j f_j(x)` from the other evaluations, rejects a nonlinear one, and accepts iff the
linear combination `r = K + ∑_j c_j f_j - (x^n - 1) h` evaluates to 0 at `x` (`acceptFork`; in
the real system this is the opening of `[r] = K [1] + ∑_j c_j Δ_j - (x^n - 1) [h]` at `x`).

`acceptFork_eq` shows the two verifiers accept exactly the same transcripts, for every prover
and every challenge, whenever the constraint system passes (K1)–(K3). Hence any soundness
statement about halo2's PIOP with the hidden columns as first-round advice transfers unchanged
to the fork (`fork_knowledgeSound`): the soundness error is the same ε.

Knowledge soundness of a PIOP: the extractor reads the first-round polynomials, so it fails
exactly when the verifier accepts although the first-round polynomials don't satisfy the
relation. The provers are deterministic (a randomized prover is a mixture of deterministic ones)
and send polynomials of the degrees the commitment scheme allows (`Prover.Bounded`).
-/

open Finset Polynomial

noncomputable section

namespace DeltaLean

variable {F : Type*} [Field F] {m : ℕ}

/-- What the verifier knows about the circuit: the domain generator `omega` of order `n`, the
quotient's degree bound `d * n`, and the fixed and verifier-computed polynomials. -/
structure Index (F : Type*) [Field F] where
  omega : F
  n : ℕ
  d : ℕ
  selector : ℕ → F[X]
  fixed : ℕ → F[X]
  known : ℕ → F[X]

/-- A deterministic prover for halo2's PIOP with the hidden columns as first-round advice. Each
message is a function of the challenges drawn before it. -/
structure Prover (F : Type*) [Field F] (m : ℕ) where
  hidden : Fin m → F[X]
  advice : ℕ → F[X]
  permuted : F → ℕ → F[X]
  products : F → F → F → ℕ → F[X]
  quotient : F → F → F → F → F[X]

/-- The degree bounds the commitments enforce: columns have fewer than `n` coefficients, the
quotient fewer than `d * n`. -/
def Prover.Bounded (P : Prover F m) (n d : ℕ) : Prop :=
  (∀ j, (P.hidden j).natDegree < n) ∧ (∀ c, (P.advice c).natDegree < n) ∧
    (∀ θ k, (P.permuted θ k).natDegree < n) ∧ (∀ θ β γ k, (P.products θ β γ k).natDegree < n) ∧
    ∀ θ β γ y, (P.quotient θ β γ y).natDegree < d * n

/-- The challenges in transcript order, `((((θ, β), γ), y), x)`. -/
abbrev Chal (F : Type*) := (((F × F) × F) × F) × F

namespace Chal
variable (c : Chal F)
/-- `θ`. -/
def theta : F := c.1.1.1.1
/-- `β`. -/
def beta : F := c.1.1.1.2
/-- `γ`. -/
def gamma : F := c.1.1.2
/-- `y`. -/
def y : F := c.1.2
/-- `x`. -/
def x : F := c.2
end Chal

/-- The verifier's evaluations: each query at `x ω^r`. -/
def env (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (c : Chal F) : Env F m where
  selector s := (I.selector s).eval (Chal.x c)
  fixed col r := (I.fixed col).eval (Chal.x c * I.omega ^ r)
  advice col r := (P.advice col).eval (Chal.x c * I.omega ^ r)
  inst col r := (inst col).eval (Chal.x c * I.omega ^ r)
  hidden j r := (P.hidden j).eval (Chal.x c * I.omega ^ r)
  known k := (I.known k).eval (Chal.x c)
  permuted k r := (P.permuted (Chal.theta c) k).eval (Chal.x c * I.omega ^ r)
  product k r :=
    (P.products (Chal.theta c) (Chal.beta c) (Chal.gamma c) k).eval (Chal.x c * I.omega ^ r)

/-- `(x^n - 1) h(x)`. -/
def quotientTerm (I : Index F) (P : Prover F m) (c : Chal F) : F :=
  (Chal.x c ^ I.n - 1) *
    (P.quotient (Chal.theta c) (Chal.beta c) (Chal.gamma c) (Chal.y c)).eval (Chal.x c)

/-- The vanishing identity at `x`: `∑_i y^i g_i(x) - (x^n - 1) h(x)`. -/
def vanishingValue (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (c : Chal F) :
    F :=
  foldY (Chal.y c)
      ((constraints cs (Chal.theta c) (Chal.beta c) (Chal.gamma c)).map
        (Expr.eval (env I inst P c))) -
    quotientTerm I P c

/-- halo2's verifier, with the hidden columns as advice it queries at `x`. -/
def acceptH2 (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (c : Chal F) :
    Prop :=
  vanishingValue cs I inst P c = 0

/-- The fork's folded form `K + ∑_j c_j f_j(x)`, computed from everything but the hidden columns. -/
def forkForm (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (c : Chal F) :
    LinearForm F m :=
  foldForms (Chal.y c)
    ((constraints cs (Chal.theta c) (Chal.beta c) (Chal.gamma c)).map
      (Expr.evalForm (env I inst P c)))

/-- `r(x)` for `r = K + ∑_j c_j f_j - (x^n - 1) h`: the answer to the fork's only query that
involves hidden columns. -/
def rValue (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (c : Chal F) : F :=
  (forkForm cs I inst P c).val (fun j => (P.hidden j).eval (Chal.x c)) - quotientTerm I P c

/-- The fork's verifier: the fold must be linear, and `r(x) = 0`. -/
def acceptFork (cs : CS F m) (I : Index F) (inst : ℕ → F[X]) (P : Prover F m) (c : Chal F) :
    Prop :=
  (forkForm cs I inst P c).nonlinear = false ∧ rValue cs I inst P c = 0

/-- Under (K1)–(K3) the fork's fold is linear and `r(x)` is the vanishing identity at `x`. -/
theorem rValue_eq (cs : CS F m) (h1 : K1 cs) (h2 : K2 cs) (h3 : K3 cs) (I : Index F)
    (inst : ℕ → F[X]) (P : Prover F m) (c : Chal F) :
    (forkForm cs I inst P c).nonlinear = false ∧
      rValue cs I inst P c = vanishingValue cs I inst P c := by
  have hlin := constraints_linear cs h1 h2 h3 (Chal.theta c) (Chal.beta c) (Chal.gamma c)
  obtain ⟨hnl, hval⟩ := foldForms_correct (env I inst P c) (Chal.y c) _ hlin
  refine ⟨hnl, ?_⟩
  have hh : (fun j => (env I inst P c).hidden j 0) = fun j => (P.hidden j).eval (Chal.x c) := by
    funext j
    simp [env]
  rw [hh] at hval
  rw [rValue, vanishingValue, forkForm, hval]

/-- **The fork's verifier is halo2's verifier.** Under (K1)–(K3), for every prover and every
challenge, the fork accepts exactly when halo2 with the hidden columns as advice accepts. -/
theorem acceptFork_iff (cs : CS F m) (h1 : K1 cs) (h2 : K2 cs) (h3 : K3 cs) (I : Index F)
    (inst : ℕ → F[X]) (P : Prover F m) (c : Chal F) :
    acceptFork cs I inst P c ↔ acceptH2 cs I inst P c := by
  obtain ⟨hnl, hr⟩ := rValue_eq cs h1 h2 h3 I inst P c
  simp only [acceptFork, acceptH2, hnl, hr, true_and]

theorem acceptFork_eq (cs : CS F m) (h1 : K1 cs) (h2 : K2 cs) (h3 : K3 cs) (I : Index F)
    (inst : ℕ → F[X]) : acceptFork cs I inst = acceptH2 cs I inst := by
  funext P c
  exact propext (acceptFork_iff cs h1 h2 h3 I inst P c)

open Classical in
/-- Knowledge soundness of a PIOP with error `ε`, against bounded deterministic provers: the
challenges on which `accept` holds but the first-round polynomials fail `rel` are at most an
`ε` fraction of all challenges. -/
def KnowledgeSound [Fintype F] (accept : Prover F m → Chal F → Prop) (rel : Prover F m → Prop)
    (bounded : Prover F m → Prop) (ε : ℝ) : Prop :=
  ∀ P, bounded P →
    ((univ.filter fun c => accept P c ∧ ¬ rel P).card : ℝ) ≤ ε * Fintype.card (Chal F)

/-- **Relative soundness.** If halo2's PIOP, with the hidden columns as first-round advice, is
knowledge-sound with error `ε` for a relation of the first-round polynomials (in the paper,
`R_rt`: the circuit's constraints hold for the witness `w` in the advice and the program `φ` in
the hidden columns), then so is the fork's PIOP, with the same `ε`, for every constraint system
that passes (K1)–(K3). -/
theorem fork_knowledgeSound [Fintype F] (cs : CS F m) (h1 : K1 cs) (h2 : K2 cs) (h3 : K3 cs)
    (I : Index F) (inst : ℕ → F[X]) (rel : (Fin m → F[X]) → (ℕ → F[X]) → Prop) (ε : ℝ)
    (h : KnowledgeSound (acceptH2 cs I inst) (fun P => rel P.hidden P.advice)
      (fun P => P.Bounded I.n I.d) ε) :
    KnowledgeSound (acceptFork cs I inst) (fun P => rel P.hidden P.advice)
      (fun P => P.Bounded I.n I.d) ε := by
  rw [acceptFork_eq cs h1 h2 h3 I inst]
  exact h

end DeltaLean
