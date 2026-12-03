import DeltaLean.Counting
import DeltaLean.ZK.Blinding
import DeltaLean.ZK.Pedersen

/-!
# Zero knowledge, part 4a: the verifier's view

An abstract model of what the verifier sees of one proof of the fork, at the level of the
polynomial IOP plus the multiopen argument. The challenges are fixed (they are uniform and
independent of the prover's randomness, so a statement for every challenge is a statement about
the joint distribution).

**The shape** (`Shape`): the public structure of the proof.

* *Blinded polynomials* `i : ι` (advice columns, the lookups' permuted columns and products, the
  permutation's products). Each has *blinding rows* `blind i`, the points `pts i` at which the
  proof contains its value (its rotations of `x`), and a *round* `rk i`: the prover computes its
  other rows from the blinding values of earlier rounds (`Earlier`).
* *Public polynomials* `pub` (fixed and instance columns, the permutation's σ polynomials).
* The *multiopen*: for each point set `s : ιS`, the polynomial
  `q_s = ∑_i cB s i · p_i + ∑_j cP s j · pub_j + cR s · r + cRP s · rp` (`qOf`), whose value at
  `x₃` the prover sends. `r` is the polynomial the verifier opens at `x` (in the fork, the
  linearized `r`) and `rp` is halo2's `random_poly`; `sr` is their point set.

**The data** (`Data`): everything the prover computes that isn't fresh randomness: the other rows
of each blinded polynomial (as functions of the blinding values of earlier rounds), `r`, and the
polynomial behind each commitment (hidden columns, quotient pieces, property quotients, the
blinded polynomials themselves, `random_poly`, the multiopen's `q'`), as functions of the
randomness drawn before them. They are arbitrary: nothing here assumes a valid witness.

**The randomness** (`Rand`): the blinding values, the `n` coefficients of `random_poly`, and one
blind per commitment, all uniform.

**The view** (`view`): every commitment; the value of every blinded polynomial at each of its
points; `random_eval = rp(x)`; and `q_s(x₃)` for every point set `s`. The proof also contains
the public polynomials' values, which are functions of the statement and the key, and the IPA's
transcript, which is assumed simulatable from the commitment, the point and the value it opens,
all functions of the view. Hidden polynomials enter only through their commitments and `r`.

`Shape.Hides` lists the conditions under which the view hides the data (`ZK/ProgramHiding.lean`).
-/

open Finset Polynomial

noncomputable section

namespace DeltaLean
namespace ZK

variable {F : Type*} [Field F] {n : ℕ}

/-- The public shape of one proof. `ι` indexes the blinded polynomials, `ιP` the public ones and
`ιS` the multiopen's point sets. -/
structure Shape (F : Type*) [Field F] (n : ℕ) (ι ιP ιS : Type*) where
  /-- The domain generator. -/
  ω : F
  /-- The evaluation challenge. -/
  x : F
  /-- The multiopen's evaluation challenge. -/
  x₃ : F
  /-- The round in which a blinded polynomial is committed. -/
  rk : ι → ℕ
  /-- The blinding rows of a blinded polynomial. -/
  blind : ι → Finset (Fin n)
  /-- The points at which the proof contains a blinded polynomial's value (not counting `x₃`). -/
  pts : ι → Finset F
  /-- The public polynomials. -/
  pub : ιP → F[X]
  /-- The multiopen's coefficient of each blinded polynomial in each point set. -/
  cB : ιS → ι → F
  /-- The multiopen's coefficient of each public polynomial in each point set. -/
  cP : ιS → ιP → F
  /-- The multiopen's coefficient of `r` in each point set. -/
  cR : ιS → F
  /-- The multiopen's coefficient of `random_poly` in each point set. -/
  cRP : ιS → F
  /-- The point set of `r` and `random_poly`. -/
  sr : ιS

namespace Shape

variable {ι ιP ιS : Type*} (S : Shape F n ι ιP ιS)

/-- The points at which the proof reveals blinded polynomial `i`, directly or through the
multiopen: its points and `x₃`. -/
def revealed [DecidableEq F] (i : ι) : Finset F := insert S.x₃ (S.pts i)

/-- The values of the blinding rows, one family per blinded polynomial. -/
abbrev Blinding := (i : ι) → S.blind i → F

/-- The blinding values of the polynomials of rounds before `i`'s. -/
abbrev Earlier (i : ι) := (j : ι) → S.rk j < S.rk i → S.blind j → F

/-- **The conditions under which the view hides the data.**
* `domain`: `ω` is a primitive `n`-th root of unity;
* `outside`: every point at which a blinded polynomial is revealed, `x₃` included, is outside the
  domain;
* `enough`: every blinded polynomial has at least as many blinding rows as points at which it is
  revealed, `x₃` included;
* `x_ne_x₃`, `two_le`: `random_poly`'s values at `x` and `x₃` are independent;
* `mask`, `only`: `random_poly` is in `r`'s point set with a nonzero coefficient, and neither `r`
  nor `random_poly` is in any other point set. -/
structure Hides [DecidableEq F] : Prop where
  domain : IsPrimitiveRoot S.ω n
  outside : ∀ i, ∀ z ∈ S.revealed i, z ^ n ≠ 1
  enough : ∀ i, (S.revealed i).card ≤ (S.blind i).card
  x_ne_x₃ : S.x ≠ S.x₃
  two_le : 2 ≤ n
  mask : S.cRP S.sr ≠ 0
  only : ∀ s, s ≠ S.sr → S.cR s = 0 ∧ S.cRP s = 0

end Shape

variable {ι ιP ιS ιC : Type*}

/-- **The prover's data**, for commitments indexed by `ιC`:
* `rows i e`: the rows of blinded polynomial `i` outside its blinding rows, given the blinding
  values `e` of the earlier rounds (its entries on the blinding rows are ignored);
* `r β`: the polynomial opened at `x`, given all blinding values;
* `com c β a`: the polynomial behind commitment `c`, given the blinding values and `random_poly`'s
  coefficients `a`. -/
structure Data (S : Shape F n ι ιP ιS) (ιC : Type*) where
  rows : (i : ι) → S.Earlier i → Fin n → F
  r : S.Blinding → F[X]
  com : ιC → S.Blinding → (Fin n → F) → F[X]

/-- The all-zero data: what the simulator runs the prover on. -/
instance (S : Shape F n ι ιP ιS) : Zero (Data S ιC) :=
  ⟨⟨fun _ _ => 0, fun _ => 0, fun _ _ _ => 0⟩⟩

/-- **The prover's randomness**: the blinding values, `random_poly`'s `n` coefficients and one
blind per commitment. -/
abbrev Rand (S : Shape F n ι ιP ιS) (ιC : Type*) := S.Blinding × (Fin n → F) × (ιC → F)

/-- Blinded polynomial `i`: the column polynomial of its rows, with the blinding values `β i` on
its blinding rows. -/
def colOf (S : Shape F n ι ιP ιS) (rows : (i : ι) → S.Earlier i → Fin n → F) (β : S.Blinding)
    (i : ι) : F[X] :=
  colPoly S.ω (S.blind i) (rows i fun j _ => β j) (β i)

/-- The multiopen's `q_s` for point set `s`: the combination of the blinded and public
polynomials, `r` and `random_poly` (with coefficients `a`) opened at the points of `s`. -/
def qOf [Fintype ι] [Fintype ιP] (S : Shape F n ι ιP ιS)
    (rows : (i : ι) → S.Earlier i → Fin n → F) (r : F[X]) (β : S.Blinding) (a : Fin n → F)
    (s : ιS) : F[X] :=
  ∑ i, C (S.cB s i) * colOf S rows β i + ∑ j, C (S.cP s j) * S.pub j + C (S.cR s) * r +
    C (S.cRP s) * finPoly a

/-- What the verifier sees of a proof (besides the public polynomials' values and the IPA's
transcript). -/
@[ext]
structure View (S : Shape F n ι ιP ιS) (ιC G : Type*) where
  /-- Every commitment. -/
  com : ιC → G
  /-- Every blinded polynomial's value at each of its points. -/
  ev : (i : ι) → S.pts i → F
  /-- `random_eval = rp(x)`. -/
  re : F
  /-- The multiopen's `q_s(x₃)` for every point set `s`. -/
  u : ιS → F

/-- The view of the proof the prover produces from data `d` and randomness `ρ = (β, a, b)`. -/
def view [Fintype ι] [Fintype ιP] {G : Type*} [AddCommGroup G] [Module F G]
    (S : Shape F n ι ιP ιS) (g : ℕ → G) (W : G) (d : Data S ιC) (ρ : Rand S ιC) :
    View S ιC G where
  com c := pedersen g W (d.com c ρ.1 ρ.2.1) (ρ.2.2 c)
  ev i z := (colOf S d.rows ρ.1 i).eval (z : F)
  re := (finPoly ρ.2.1).eval S.x
  u s := (qOf S d.rows (d.r ρ.1) ρ.1 ρ.2.1 s).eval S.x₃

end ZK
end DeltaLean
