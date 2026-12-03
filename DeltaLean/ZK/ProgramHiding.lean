import DeltaLean.ZK.View
import DeltaLean.ZK.Opening

/-!
# Zero knowledge, part 4b: program hiding

**Translation** (`translation`): under `Shape.Hides`, for any two data `d` and `d'` (two
programs, two witnesses, anything else the prover computes) there is a bijection `T` of the
randomness with `view d' (T ρ) = view d ρ` for every `ρ`. It works component by component:

1. *Blinding values* (`shiftB`). Polynomial by polynomial, in the order of the rounds, shift the
   blinding values so that the polynomial keeps its value at every point where it is revealed,
   `x₃` included (`exists_blinding_shift`). Each shift depends on the blinding values of earlier
   rounds, through the rows the prover computes from them, so the map is triangular and still
   injective (`rankShift_injective`).
2. *`random_poly`* (`rpShift`). Add a polynomial that is `0` at `x` and makes up, at `x₃`, for
   the change of `r(x₃)` in `r`'s point set (`exists_rp`). `random_eval` and every `q_s(x₃)` stay
   the same: the blinded polynomials keep their values at `x₃` by step 1, the public ones don't
   change, and `r` and `random_poly` appear in no other point set.
3. *Blinds* (`blindFix`). Shift every blind so that every commitment stays the same
   (`pedersen_shift`).

**Program hiding** (`programHiding`): for every view `v`, `#{ρ | view d ρ = v} = #{ρ | view d' ρ = v}`.
With uniform randomness, the view has the same distribution for every program and witness.

**The simulator** (`simulator`): the honest prover run on the all-zero data; it needs no program
and no witness.
-/

open Finset Polynomial

noncomputable section

namespace DeltaLean
namespace ZK

section RankShift

variable {ι : Type*} (rk : ι → ℕ) {V : ι → Type*}

set_option linter.unusedVariables false in
/-- Values shifted round by round: entry `i` gets `g i e e'`, where `e` holds the old and `e'`
the new entries of the earlier rounds. -/
def rankShift [∀ i, Add (V i)]
    (g : (i : ι) → ((j : ι) → rk j < rk i → V j) → ((j : ι) → rk j < rk i → V j) → V i)
    (β : (i : ι) → V i) (i : ι) : V i :=
  β i + g i (fun j _ => β j) (fun j hj => rankShift g β j)
termination_by rk i
decreasing_by exact hj

theorem rankShift_eq [∀ i, Add (V i)]
    (g : (i : ι) → ((j : ι) → rk j < rk i → V j) → ((j : ι) → rk j < rk i → V j) → V i)
    (β : (i : ι) → V i) (i : ι) :
    rankShift rk g β i = β i + g i (fun j _ => β j) (fun j _ => rankShift rk g β j) := by
  rw [rankShift]

/-- The round-by-round shift is injective: round by round, the old entries are the new ones
minus a shift that depends only on earlier rounds. -/
theorem rankShift_injective [∀ i, AddGroup (V i)]
    (g : (i : ι) → ((j : ι) → rk j < rk i → V j) → ((j : ι) → rk j < rk i → V j) → V i) :
    Function.Injective (rankShift rk g) := by
  intro β β' h
  have key : ∀ k, ∀ i, rk i = k → β i = β' i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      have hi' := congrFun h i
      rw [rankShift_eq, rankShift_eq] at hi'
      have e1 : (fun j (_ : rk j < rk i) => β j) = fun j _ => β' j := by
        funext j hj
        exact ih (rk j) (hi ▸ hj) j rfl
      have e2 : (fun j (_ : rk j < rk i) => rankShift rk g β j) =
          fun j _ => rankShift rk g β' j := by
        funext j _
        exact congrFun h j
      rw [e1, e2] at hi'
      exact add_right_cancel hi'
  funext i
  exact key _ i rfl

end RankShift

variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {ι ιP ιS ιC : Type*}
  [Fintype ι] [Fintype ιP] {G : Type*} [AddCommGroup G] [Module F G]

namespace Translation

variable (S : Shape F n ι ιP ιS) (hS : S.Hides)

/-- The shift of polynomial `i`'s blinding values when its other rows change from `v` to `v'`
(`exists_blinding_shift`). -/
def σ (i : ι) (v v' : Fin n → F) : S.blind i → F :=
  Classical.choose
    (exists_blinding_shift hS.domain (S.blind i) (S.revealed i) (hS.outside i) (hS.enough i) v v')

omit [Fintype ι] [Fintype ιP] in
theorem σ_spec (i : ι) (v v' : Fin n → F) (s : S.blind i → F) :
    ∀ z ∈ S.revealed i,
      (colPoly S.ω (S.blind i) v' (s + σ S hS i v v')).eval z =
        (colPoly S.ω (S.blind i) v s).eval z :=
  Classical.choose_spec
    (exists_blinding_shift hS.domain (S.blind i) (S.revealed i) (hS.outside i) (hS.enough i) v v') s

/-- Step 1: the blinding values, shifted round by round, from data `d` to data `d'`. -/
def shiftB (d d' : Data S ιC) : S.Blinding → S.Blinding :=
  rankShift S.rk fun i e e' => σ S hS i (d.rows i e) (d'.rows i e')

omit [Fintype ι] [Fintype ιP] in
/-- Under data `d'`, the shifted blinding values give every blinded polynomial the values it had
under data `d` at every point where it is revealed. -/
theorem colOf_shiftB (d d' : Data S ιC) (β : S.Blinding) (i : ι) :
    ∀ z ∈ S.revealed i,
      (colOf S d'.rows (shiftB S hS d d' β) i).eval z = (colOf S d.rows β i).eval z := by
  intro z hz
  simp only [colOf, shiftB]
  rw [rankShift_eq S.rk _ β i]
  exact σ_spec S hS i _ _ (β i) z hz

/-- Step 2: a polynomial that is `0` at `x` and `t` at `x₃` (`exists_rp`). -/
def rpShift (t : F) : Fin n → F :=
  Classical.choose (exists_rp hS.x_ne_x₃ hS.two_le 0 t)

omit [Fintype ι] [Fintype ιP] in
theorem rpShift_x (t : F) : (finPoly (rpShift S hS t)).eval S.x = 0 :=
  (Classical.choose_spec (exists_rp hS.x_ne_x₃ hS.two_le 0 t)).1

omit [Fintype ι] [Fintype ιP] in
theorem rpShift_x₃ (t : F) : (finPoly (rpShift S hS t)).eval S.x₃ = t :=
  (Classical.choose_spec (exists_rp hS.x_ne_x₃ hS.two_le 0 t)).2

variable (g : ℕ → G) {W : G} (hW : Function.Bijective fun b : F => b • W)

/-- Step 3: the shift of a blind that keeps the commitment when `p` becomes `p'`
(`pedersen_shift`). -/
def blindFix (p p' : F[X]) : F := Classical.choose (pedersen_shift hW g p p')

omit [DecidableEq F] in
theorem blindFix_spec (p p' : F[X]) (b : F) :
    pedersen g W p' (b + blindFix g hW p p') = pedersen g W p b :=
  Classical.choose_spec (pedersen_shift hW g p p') b

/-- The bijection of the randomness. -/
def trans (d d' : Data S ιC) (ρ : Rand S ιC) : Rand S ιC :=
  (shiftB S hS d d' ρ.1,
    ρ.2.1 + rpShift S hS (S.cR S.sr * ((d.r ρ.1).eval S.x₃ -
      (d'.r (shiftB S hS d d' ρ.1)).eval S.x₃) / S.cRP S.sr),
    fun c => ρ.2.2 c + blindFix g hW (d.com c ρ.1 ρ.2.1)
      (d'.com c (shiftB S hS d d' ρ.1) (ρ.2.1 + rpShift S hS (S.cR S.sr *
        ((d.r ρ.1).eval S.x₃ - (d'.r (shiftB S hS d d' ρ.1)).eval S.x₃) / S.cRP S.sr))))

omit [Fintype ι] [Fintype ιP] in
theorem trans_injective (d d' : Data S ιC) : Function.Injective (trans S hS g hW d d') := by
  rintro ⟨β, a, b⟩ ⟨β', a', b'⟩ h
  simp only [trans, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hβ : β = β' := rankShift_injective S.rk _ h1
  subst hβ
  have ha : a = a' := add_right_cancel h2
  subst ha
  have hb : b = b' := funext fun c => add_right_cancel (congrFun h3 c)
  subst hb
  rfl

theorem view_trans (d d' : Data S ιC) (ρ : Rand S ιC) :
    view S g W d' (trans S hS g hW d d' ρ) = view S g W d ρ := by
  obtain ⟨β, a, b⟩ := ρ
  have hcols : ∀ i, (colOf S d'.rows (shiftB S hS d d' β) i).eval S.x₃ =
      (colOf S d.rows β i).eval S.x₃ :=
    fun i => colOf_shiftB S hS d d' β i S.x₃ (mem_insert_self _ _)
  apply View.ext
  · funext c
    exact blindFix_spec g hW _ _ _
  · funext i z
    exact colOf_shiftB S hS d d' β i z (mem_insert_of_mem z.2)
  · simp only [view, trans, finPoly_add, eval_add, rpShift_x, add_zero]
  · funext s
    simp only [view, trans, qOf, eval_add, eval_finsetSum, eval_mul, eval_C, finPoly_add, hcols]
    by_cases hs : s = S.sr
    · subst hs
      rw [rpShift_x₃]
      field_simp [hS.mask]
      ring
    · obtain ⟨h1, h2⟩ := hS.only s hs
      rw [h1, h2]
      ring

end Translation

variable [Fintype F] [DecidableEq ι] [Fintype ιC] [DecidableEq ιC]

omit [DecidableEq ι] [DecidableEq ιC] in
/-- **Translation.** Under `Shape.Hides`, for any two data `d` and `d'` there is a bijection `T`
of the randomness with `view d' (T ρ) = view d ρ` for every `ρ`. -/
theorem translation (S : Shape F n ι ιP ιS) (hS : S.Hides) (g : ℕ → G) {W : G}
    (hW : Function.Bijective fun b : F => b • W) (d d' : Data S ιC) :
    ∃ T : Rand S ιC ≃ Rand S ιC, ∀ ρ, view S g W d' (T ρ) = view S g W d ρ :=
  ⟨Equiv.ofBijective _ (Translation.trans_injective S hS g hW d d').bijective_of_finite,
    Translation.view_trans S hS g hW d d'⟩

open Classical in
/-- **Program hiding.** Under `Shape.Hides`, for any two data `d` and `d'` (programs, witnesses,
quotients) and every view `v`, as many random tapes produce `v` from `d` as from `d'`: with
uniform randomness the view has the same distribution whatever the program and the witness. -/
theorem programHiding (S : Shape F n ι ιP ιS) (hS : S.Hides) (g : ℕ → G) {W : G}
    (hW : Function.Bijective fun b : F => b • W) (d d' : Data S ιC) (v : View S ιC G) :
    (univ.filter fun ρ : Rand S ιC => view S g W d ρ = v).card =
      (univ.filter fun ρ : Rand S ιC => view S g W d' ρ = v).card := by
  obtain ⟨T, hT⟩ := translation S hS g hW d d'
  exact Finset.card_equiv T fun ρ => by simp only [mem_filter, mem_univ, true_and, hT]

open Classical in
/-- **The simulator** is the honest prover run on the all-zero data, which needs no program and
no witness: its view has the same distribution as the real one. -/
theorem simulator (S : Shape F n ι ιP ιS) (hS : S.Hides) (g : ℕ → G) {W : G}
    (hW : Function.Bijective fun b : F => b • W) (d : Data S ιC) (v : View S ιC G) :
    (univ.filter fun ρ : Rand S ιC => view S g W d ρ = v).card =
      (univ.filter fun ρ : Rand S ιC => view S g W 0 ρ = v).card :=
  programHiding S hS g hW d 0 v

end ZK
end DeltaLean
