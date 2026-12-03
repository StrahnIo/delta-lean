import DeltaLean.NonInterference

/-!
# The delta runtime's constraint system, and non-interference for it

The constraints are transcribed from the code:

* `Engine`: `delta-runtime/src/circuit.rs`, `configure_flex_gates` (universal, carry, is-zero,
  compare-to-bit, and the registers' start at zero) and `configure_range_lookup` (the range-word
  lookup a generic host uses);
* `Zuring`: `zuring-runtime/src/v2/circuit.rs`, the same flex gates, Orchard's combined lookup
  into its Sinsemilla table, the Sinsemilla slot's gates, and the copies from the tail row into
  the slot.

Expressions are built as halo2 builds them: `a - b` is `a + (-b)`, `x * c` for a field constant
`c` is `scale`, and `x.square()` is `x * x`. Advice columns are the code's (`shape.rs` `col`,
`spec.rs` `hash_col`), and hidden column `j` is `H::ALL[j]`. `q_flex` and `q_hash` are fixed
columns 0 and 1 of the model, the slot's selectors `s_init`, `s_word`, `s_last` and `s_final`
are selectors 0 to 3, and the engine's `s_start` is selector 4. `s0x`, `s0y`, `twoInv` and the
table `S` stand for Orchard's
`SINSEMILLA_S[0]`, `TWO_INV` and `SINSEMILLA_S`.

The transcription is checked, not trusted: `DeltaLean/Export/Checks.lean` proves it equal to the
constraint systems exported from the Rust code. The toy host's gates and lookup input are
`Engine.flexGates` and `Engine.word`, with `s_start` renumbered as in the toy system
(`Export.Toy.gates_eq`, `Export.Toy.lookups_eq`); the measured system's gates and lookup inputs
after Orchard's are `Engine.flexGates ++ Zuring.slotGates` and `[Engine.word, Zuring.xIn s0x,
Zuring.yIn s0y twoInv]` at Orchard's own constants, with `q_flex`, `q_hash` and the selectors
renumbered as in the real system
(`Export.Zuring.runtime_gates`, `Export.Zuring.runtime_lookups`); and the runtime's copies besides
the port wiring are `Zuring.tailCopies` (`Export.Zuring.slotCopies_eq`). The corollaries for the
real systems, with the hypotheses checked there, are `Export.Toy.nonInterference`,
`Export.Zuring.nonInterference` and `Export.Zuring.nonInterference_layout`.

Results:

* `Engine.nonInterference_engine`, `Zuring.nonInterference_zuring`: the corollary, with
  confinement;
* `Engine.depends_on_host_without_confinement` (and the Zuring version): a program that is zero
  on every runtime row (so `k_p = 0` on every flex row, for every port) but sets `QR = 1` on a
  host row `i0` makes acceptance depend on the host's cell `(ACC, i0 + 1)`. If that cell holds
  port `p`, acceptance depends on port `p`'s value;
* `Engine.nonInterference_fails` (and the Zuring version): so without confinement the corollary's
  conclusion fails.
-/

open Classical

noncomputable section

namespace DeltaLean

variable {F : Type*} [Field F]

namespace Engine

/-- `S_X` (`shape.rs`, `col`). -/
abbrev S_X : ℕ := 1
/-- `ACC`. -/
abbrev ACC : ℕ := 2
/-- `S_Y`. -/
abbrev S_Y : ℕ := 3
/-- `BIT`. -/
abbrev BIT : ℕ := 4
/-- `REG`: register `j` is column `REG + j`. -/
abbrev REG : ℕ := 5
/-- `PORT`. -/
abbrev PORT : ℕ := 9

/-- Hidden column `j` at the current row. -/
def hid (j : Fin 24) : Expr F 24 := .hidden j 0
/-- Advice column `c` at rotation `r`. -/
def adv (c : ℕ) (r : ℤ) : Expr F 24 := .advice c r
/-- `q_flex` at the current row. -/
def qFlex : Expr F 24 := .fixed 0 0
/-- `1`. -/
def one : Expr F 24 := .const 1
/-- `a - b`, as halo2 builds it. -/
def sub (a b : Expr F 24) : Expr F 24 := .add a (.neg b)
/-- Register `j` at the current row. -/
def reg (j : ℕ) : Expr F 24 := adv (REG + j) 0

/-- `∑_k c_k R_0^k`, as the loop in `configure_flex_gates` builds it. -/
def chainPoly : Expr F 24 :=
  let r0 := reg 0
  let w1 := Expr.mul r0 r0
  let w2 := Expr.mul w1 r0
  let w3 := Expr.mul w2 r0
  let w4 := Expr.mul w3 r0
  let w5 := Expr.mul w4 r0
  .add (.add (.add (.add (.add (.add (hid 1) (.mul (hid 2) r0)) (.mul (hid 3) w1))
    (.mul (hid 4) w2)) (.mul (hid 5) w3)) (.mul (hid 6) w4)) (.mul (hid 7) w5)

/-- `k_0 + k_p · port + m R_0 R_1 + ∑_j k_j R_j`. -/
def linear : Expr F 24 :=
  .add (.add (.add (.add
    (.add (.add (hid 8) (.mul (hid 13) (adv PORT 0))) (.mul (.mul (hid 14) (reg 0)) (reg 1)))
    (.mul (hid 9) (reg 0))) (.mul (hid 10) (reg 1))) (.mul (hid 11) (reg 2))) (.mul (hid 12) (reg 3))

/-- The universal gate: `q (e · acc' - acc · poly - linear)`. -/
def universal : Expr F 24 :=
  .mul qFlex (sub (sub (.mul (hid 0) (adv ACC 1)) (.mul (adv ACC 0) chainPoly)) linear)

/-- The carry of register `j < 3` (write flag `w`): `q (R_j' - R_j - w (acc - R_j))`. -/
def carry (w : Fin 24) (j : ℕ) : Expr F 24 :=
  .mul qFlex (sub (sub (adv (REG + j) 1) (reg j)) (.mul (hid w) (sub (adv ACC 0) (reg j))))

/-- The carry of `R_3`, which can also take the row's bit. -/
def carryBit : Expr F 24 :=
  .mul qFlex (sub (sub (sub (adv (REG + 3) 1) (reg 3)) (.mul (hid 18) (sub (adv ACC 0) (reg 3))))
    (.mul (hid 19) (sub (adv BIT 0) (reg 3))))

/-- Is-zero: `q · iz · (R_0 · inv - 1 + acc)`. -/
def isZero1 : Expr F 24 :=
  .mul (.mul qFlex (hid 20)) (.add (sub (.mul (reg 0) (adv S_Y 0)) one) (adv ACC 0))

/-- Is-zero: `q · iz · R_0 · acc`. -/
def isZero2 : Expr F 24 := .mul (.mul (.mul qFlex (hid 20)) (reg 0)) (adv ACC 0)

/-- Compare-to-bit: `q · cb · (acc - (2 bit - 1) R_0 + (1 - bit))`. -/
def cmpBit1 : Expr F 24 :=
  .mul (.mul qFlex (hid 21))
    (.add (sub (adv ACC 0) (.mul (sub (.scale (adv BIT 0) 2) one) (reg 0))) (sub one (adv BIT 0)))

/-- Compare-to-bit: `q · cb · bit · (1 - bit)`. -/
def cmpBit2 : Expr F 24 := .mul (.mul (.mul qFlex (hid 21)) (adv BIT 0)) (sub one (adv BIT 0))

/-- `s_start`, the model's selector 4: on the first flex row. -/
def sStart : Expr F 24 := .selector 4

/-- Registers start at zero: `s_start · R_j`. No gate carries values into the first flex row, so
this is what fixes the registers there. -/
def start (j : ℕ) : Expr F 24 := .mul sStart (reg j)

/-- The flex gates. -/
def flexGates : List (Expr F 24) :=
  [universal, carry 15 0, carry 16 1, carry 17 2, carryBit, isZero1, isZero2, cmpBit1, cmpBit2,
   start 0, start 1, start 2, start 3]

/-- The range-word lookup's input (`configure_range_lookup`): `QW · acc - QR · acc' · 2^10`. -/
def word : Expr F 24 := sub (.mul (hid 22) (adv ACC 0)) (.scale (.mul (hid 23) (adv ACC 1)) 1024)

/-- The range table, `0, …, 2^10 - 1`. -/
def rangeTable : Set (List F) := {t | ∃ w : ℕ, w < 1024 ∧ t = [(w : F)]}

/-- The engine on a generic host: the flex gates and the range lookup. -/
def runtime : Runtime F 24 where
  gates := flexGates
  switches := [.fixed 0, .selector 4]
  inputs := [word]
  table := rangeTable
  copies := []
  portCol := PORT
  kp := 13

theorem runtime_wf : (runtime (F := F)).wf = true := rfl

theorem runtime_base : (runtime (F := F)).inputs.map Expr.cwhz = [(0 : F)].map some := by
  simp [runtime, word, sub, hid, adv, Expr.cwhz]

theorem zero_mem_rangeTable : [(0 : F)] ∈ (rangeTable : Set (List F)) :=
  ⟨0, by norm_num, by simp⟩

/-- **Non-interference for the engine**, with confinement. -/
theorem nonInterference_engine (L : Layout F) {P : ℕ} (W : Wiring P)
    (hpl : (runtime (F := F)).Placed L) (φ : Fin 24 → ℤ → F)
    (hconf : ∀ j i, i ∉ L.active → φ j i = 0)
    (p : Fin P) (hkp : ∀ i, W.portAt i = some p → φ 13 i = 0) :
    ∃ Pred : (Fin P → F) → Prop,
      (∀ h, runtime.Accepts L W φ h ↔ Pred (W.ports h)) ∧
        ∀ v v' : Fin P → F, (∀ q, q ≠ p → v q = v' q) → (Pred v ↔ Pred v') :=
  nonInterference runtime L W runtime_wf hpl [0] runtime_base zero_mem_rangeTable φ hconf p hkp

/-- The counterexample's program: zero everywhere except `QR = 1` on row `i0`. -/
def qrAt (i0 : ℤ) : Fin 24 → ℤ → F := fun j i => if j = 23 ∧ i = i0 then 1 else 0

/-- The host trace that holds `-1` in cell `(ACC, i1)` and 0 elsewhere. -/
def minusOneAt (i1 : ℤ) : ℕ → ℤ → F := fun c i => if c = ACC ∧ i = i1 then -1 else 0

theorem flexGates_zero (L : Layout F) (i0 i : ℤ) :
    ∀ g ∈ (flexGates : List (Expr F 24)), g.eval (envAt L 0 (qrAt i0) i) = 0 := by
  intro g hg
  simp only [flexGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Expr.eval, envAt, qrAt, universal, carry, carryBit, isZero1, isZero2, cmpBit1, cmpBit2,
      start, sStart, chainPoly, linear, sub, hid, adv, qFlex, one, reg]

theorem word_zero (L : Layout F) (i0 i : ℤ) : word.eval (envAt L 0 (qrAt i0) i) = (0 : F) := by
  simp [Expr.eval, envAt, qrAt, word, sub, hid, adv]

/-- With `QR = 1` on row `i0` and the host's `-1` in `(ACC, i0 + 1)`, the word is `2^10`. -/
theorem word_bad (L : Layout F) (i0 : ℤ) (hi1 : i0 + 1 ∉ L.cells) (r : ℕ → ℤ → F) :
    word.eval (envAt L (merge L (minusOneAt (i0 + 1)) r) (qrAt i0) i0) = (1024 : F) := by
  simp [Expr.eval, envAt, qrAt, word, sub, hid, adv, merge, minusOneAt, hi1]

/-- **Without confinement, acceptance depends on the host.** The program `qrAt i0` vanishes on
every active row, and `k_p` vanishes everywhere. Yet it is accepted next to the all-zero host
trace and rejected next to the trace with `-1` in the host cell `(ACC, i0 + 1)`. The two traces
have the same port values, except at port `p` if `p` sits in that cell. This needs a field of
characteristic above `2^10`, as Pallas's is. -/
theorem depends_on_host_without_confinement (hF : ∀ w : ℕ, w < 1024 → (w : F) ≠ 1024)
    (L : Layout F) {P : ℕ} (W : Wiring P) (i0 : ℤ) (hi0 : i0 ∉ L.active)
    (hi1 : i0 + 1 ∉ L.cells) (p : Fin P)
    (hother : ∀ q, q ≠ p → W.portCell q ≠ (ACC, i0 + 1)) :
    (∀ j i, i ∈ L.active → qrAt (F := F) i0 j i = 0) ∧ (∀ i, qrAt (F := F) i0 13 i = 0) ∧
      (∀ q, q ≠ p → W.ports (0 : ℕ → ℤ → F) q = W.ports (minusOneAt (i0 + 1)) q) ∧
      runtime.Accepts L W (qrAt i0) 0 ∧ ¬ runtime.Accepts L W (qrAt i0) (minusOneAt (i0 + 1)) := by
  have hm : merge L (0 : ℕ → ℤ → F) 0 = 0 := by
    funext c i
    simp [merge]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j i hi
    simp only [qrAt]
    rw [if_neg]
    rintro ⟨-, rfl⟩
    exact hi0 hi
  · intro i
    simp [qrAt]
  · intro q hq
    have hne : ¬ ((W.portCell q).1 = ACC ∧ (W.portCell q).2 = i0 + 1) := by
      rintro ⟨h1, h2⟩
      exact hother q hq (Prod.ext h1 h2)
    simp only [Wiring.ports, minusOneAt, Pi.zero_apply]
    rw [if_neg hne]
  · refine ⟨0, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i g hg
      rw [hm]
      exact flexGates_zero L i0 i g hg
    · intro i
      rw [hm]
      show [word.eval (envAt L 0 (qrAt i0) i)] ∈ (rangeTable : Set (List F))
      rw [word_zero]
      exact zero_mem_rangeTable
    · intro cc hcc
      simp [runtime] at hcc
    · intro i q _
      simp [Wiring.ports]
  · rintro ⟨r, ⟨-, hlook, -⟩, -⟩
    have h0 := hlook i0
    change [word.eval (envAt L (merge L (minusOneAt (i0 + 1)) r) (qrAt i0) i0)] ∈
      (rangeTable : Set (List F)) at h0
    rw [word_bad L i0 hi1 r] at h0
    obtain ⟨w, hw, hweq⟩ := h0
    simp only [List.cons.injEq, and_true] at hweq
    exact hF w hw hweq.symm

/-- **So the corollary fails without confinement**: for `qrAt i0`, which has `k_p = 0` on every
row, no predicate of the port values that ignores port `p` decides acceptance. -/
theorem nonInterference_fails (hF : ∀ w : ℕ, w < 1024 → (w : F) ≠ 1024)
    (L : Layout F) {P : ℕ} (W : Wiring P) (i0 : ℤ) (hi0 : i0 ∉ L.active)
    (hi1 : i0 + 1 ∉ L.cells) (p : Fin P)
    (hother : ∀ q, q ≠ p → W.portCell q ≠ (ACC, i0 + 1)) :
    ¬ ∃ Pred : (Fin P → F) → Prop,
        (∀ h, runtime.Accepts L W (qrAt i0) h ↔ Pred (W.ports h)) ∧
          ∀ v v' : Fin P → F, (∀ q, q ≠ p → v q = v' q) → (Pred v ↔ Pred v') := by
  rintro ⟨Pred, hP, hind⟩
  obtain ⟨-, -, hagree, hacc, hnacc⟩ :=
    depends_on_host_without_confinement hF L W i0 hi0 hi1 p hother
  exact hnacc ((hP _).2 ((hind _ _ hagree).1 ((hP _).1 hacc)))

end Engine

namespace Zuring

open Engine (S_X S_Y ACC REG PORT hid adv qFlex sub flexGates word qrAt minusOneAt
  flexGates_zero word_zero word_bad)

/-- `X_A` (`spec.rs`, `hash_col`). -/
abbrev X_A : ℕ := 0
/-- `X_P`. -/
abbrev X_P : ℕ := 1
/-- `Z`. -/
abbrev Z : ℕ := 2
/-- `LAMBDA_1`. -/
abbrev LAMBDA_1 : ℕ := 3
/-- `LAMBDA_2`. -/
abbrev LAMBDA_2 : ℕ := 4
/-- `MULT`. -/
abbrev MULT : ℕ := 5

/-- `q_hash` at the current row. -/
def qHash : Expr F 24 := .fixed 1 0

/-- `2 y_A = (λ_1 + λ_2)(x_A - x_R)` with `x_R = λ_1^2 - x_A - x_P` (`twice_y_a`). -/
def twiceYA (xA xP l1 l2 : Expr F 24) : Expr F 24 :=
  .mul (.add l1 l2) (sub xA (sub (sub (.mul l1 l1) xA) xP))

/-- `s_init · (2 y_Q - 2 y_A)`. -/
def init1 : Expr F 24 :=
  .mul (.selector 0) (sub (.scale (hid 1) 2) (twiceYA (adv X_A 0) (adv X_P 0) (adv LAMBDA_1 0)
    (adv LAMBDA_2 0)))

/-- `s_init · (x_A - x_Q)`. -/
def init2 : Expr F 24 := .mul (.selector 0) (sub (adv X_A 0) (hid 2))

/-- `λ_2^2 - (x_A' + x_R + x_A)`. -/
def secant : Expr F 24 :=
  sub (.mul (adv LAMBDA_2 0) (adv LAMBDA_2 0))
    (.add (.add (adv X_A 1) (sub (sub (.mul (adv LAMBDA_1 0) (adv LAMBDA_1 0)) (adv X_A 0))
      (adv X_P 0))) (adv X_A 0))

/-- `4 λ_2 (x_A - x_A')`. -/
def lhs : Expr F 24 := .mul (.scale (adv LAMBDA_2 0) 4) (sub (adv X_A 0) (adv X_A 1))

/-- `2 y_A` on this row. -/
def yCur : Expr F 24 := twiceYA (adv X_A 0) (adv X_P 0) (adv LAMBDA_1 0) (adv LAMBDA_2 0)

/-- `2 y_A` on the next row. -/
def yNext : Expr F 24 := twiceYA (adv X_A 1) (adv X_P 1) (adv LAMBDA_1 1) (adv LAMBDA_2 1)

/-- The Sinsemilla slot's gates. -/
def slotGates : List (Expr F 24) :=
  [init1, init2,
   .mul (.selector 1) secant,
   .mul (.selector 1) (sub (sub lhs (.scale yCur 2)) (.scale yNext 2)),
   .mul (.selector 2) secant,
   .mul (.selector 2) (sub (sub lhs (.scale yCur 2)) (.scale (adv LAMBDA_1 1) 4)),
   .mul (.mul (.selector 3) (sub (.mul (hid 3) (adv X_A 0)) (hid 4))) (adv MULT 0)]

/-- `y_P` from the λs, for the lookup. -/
def yP (twoInv : F) : Expr F 24 :=
  sub (.scale (twiceYA (adv X_A 0) (adv X_P 0) (adv LAMBDA_1 0) (adv LAMBDA_2 0)) twoInv)
    (.mul (adv LAMBDA_1 0) (sub (adv X_A 0) (adv X_P 0)))

/-- The lookup's `x` input: `S_0.x + QW (s_x - S_0.x)`. -/
def xIn (s0x : F) : Expr F 24 := .add (.const s0x) (.mul (hid 22) (sub (adv S_X 0) (.const s0x)))

/-- The lookup's `y` input: `S_0.y + QW (q_flex s_y + q_hash y_P - (q_flex + q_hash) S_0.y)`. -/
def yIn (s0y twoInv : F) : Expr F 24 :=
  .add (.const s0y) (.mul (hid 22)
    (sub (.add (.mul qFlex (adv S_Y 0)) (.mul qHash (yP twoInv))) (.mul (.add qFlex qHash) (.const s0y))))

/-- Orchard's Sinsemilla table: rows `(i, S_i.x, S_i.y)` for `i < 2^10`. -/
def sinsemillaTable (S : ℕ → F × F) : Set (List F) :=
  {t | ∃ i : ℕ, i < 1024 ∧ t = [(i : F), (S i).1, (S i).2]}

/-- The tail registers' copies into the slot (rows `TAIL = 1980`, `HASH_START = 1981`,
`HASH_FINAL = 2033`, 26 words per piece). -/
def tailCopies : List ((ℕ × ℤ) × (ℕ × ℤ)) :=
  [((REG, 1980), (Z, 1981)), ((REG + 1, 1980), (Z, 1981 + 26)), ((REG + 2, 1980), (MULT, 2033))]

/-- Zuring's runtime: the flex gates, the slot's gates, the Sinsemilla lookup, the tail copies. -/
def runtime (s0x s0y twoInv : F) (S : ℕ → F × F) : Runtime F 24 where
  gates := flexGates ++ slotGates
  switches := [.fixed 0, .selector 0, .selector 1, .selector 2, .selector 3, .selector 4]
  inputs := [word, xIn s0x, yIn s0y twoInv]
  table := sinsemillaTable S
  copies := tailCopies
  portCol := PORT
  kp := 13

theorem runtime_wf (s0x s0y twoInv : F) (S : ℕ → F × F) : (runtime s0x s0y twoInv S).wf = true :=
  rfl

theorem runtime_base (s0x s0y twoInv : F) (S : ℕ → F × F) :
    (runtime s0x s0y twoInv S).inputs.map Expr.cwhz = [0, s0x, s0y].map some := by
  simp [runtime, word, xIn, yIn, yP, twiceYA, sub, hid, adv, qFlex, qHash, Expr.cwhz]

theorem base_mem (s0x s0y : F) (S : ℕ → F × F) (hS : S 0 = (s0x, s0y)) :
    [0, s0x, s0y] ∈ sinsemillaTable S :=
  ⟨0, by norm_num, by simp [hS]⟩

/-- **Non-interference for Zuring**, with confinement. -/
theorem nonInterference_zuring (s0x s0y twoInv : F) (S : ℕ → F × F) (hS : S 0 = (s0x, s0y))
    (L : Layout F) {P : ℕ} (W : Wiring P) (hpl : (runtime s0x s0y twoInv S).Placed L)
    (φ : Fin 24 → ℤ → F) (hconf : ∀ j i, i ∉ L.active → φ j i = 0)
    (p : Fin P) (hkp : ∀ i, W.portAt i = some p → φ 13 i = 0) :
    ∃ Pred : (Fin P → F) → Prop,
      (∀ h, (runtime s0x s0y twoInv S).Accepts L W φ h ↔ Pred (W.ports h)) ∧
        ∀ v v' : Fin P → F, (∀ q, q ≠ p → v q = v' q) → (Pred v ↔ Pred v') :=
  nonInterference _ L W (runtime_wf s0x s0y twoInv S) hpl _ (runtime_base s0x s0y twoInv S)
    (base_mem s0x s0y S hS) φ hconf p hkp

theorem slotGates_zero (L : Layout F) (i0 i : ℤ) :
    ∀ g ∈ (slotGates : List (Expr F 24)), g.eval (envAt L 0 (qrAt i0) i) = 0 := by
  intro g hg
  simp only [slotGates, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Expr.eval, envAt, qrAt, init1, init2, secant, lhs, yCur, yNext, twiceYA, sub, hid, adv]

theorem inputs_zero (s0x s0y twoInv : F) (L : Layout F) (i0 i : ℤ) :
    [word.eval (envAt L 0 (qrAt i0) i), (xIn s0x).eval (envAt L 0 (qrAt i0) i),
      (yIn s0y twoInv).eval (envAt L 0 (qrAt i0) i)] = [0, s0x, s0y] := by
  rw [word_zero]
  simp [Expr.eval, envAt, qrAt, xIn, yIn, sub, hid, adv]

/-- **Without confinement, acceptance depends on the host**, for Zuring's constraint system: the
same program and host traces as `Engine.depends_on_host_without_confinement`. -/
theorem depends_on_host_without_confinement (s0x s0y twoInv : F) (S : ℕ → F × F)
    (hS : S 0 = (s0x, s0y)) (hF : ∀ w : ℕ, w < 1024 → (w : F) ≠ 1024)
    (L : Layout F) {P : ℕ} (W : Wiring P) (i0 : ℤ) (hi0 : i0 ∉ L.active)
    (hi1 : i0 + 1 ∉ L.cells) (p : Fin P)
    (hother : ∀ q, q ≠ p → W.portCell q ≠ (ACC, i0 + 1)) :
    (∀ j i, i ∈ L.active → qrAt (F := F) i0 j i = 0) ∧ (∀ i, qrAt (F := F) i0 13 i = 0) ∧
      (∀ q, q ≠ p → W.ports (0 : ℕ → ℤ → F) q = W.ports (minusOneAt (i0 + 1)) q) ∧
      (runtime s0x s0y twoInv S).Accepts L W (qrAt i0) 0 ∧
      ¬ (runtime s0x s0y twoInv S).Accepts L W (qrAt i0) (minusOneAt (i0 + 1)) := by
  obtain ⟨h1, h2, h3, -, -⟩ := Engine.depends_on_host_without_confinement hF L W i0 hi0 hi1 p hother
  have hm : merge L (0 : ℕ → ℤ → F) 0 = 0 := by
    funext c i
    simp [merge]
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · refine ⟨0, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i g hg
      rw [hm]
      simp only [runtime, List.mem_append] at hg
      rcases hg with hg | hg
      · exact flexGates_zero L i0 i g hg
      · exact slotGates_zero L i0 i g hg
    · intro i
      rw [hm]
      show [word.eval (envAt L 0 (qrAt i0) i), (xIn s0x).eval (envAt L 0 (qrAt i0) i),
        (yIn s0y twoInv).eval (envAt L 0 (qrAt i0) i)] ∈ sinsemillaTable S
      rw [inputs_zero]
      exact base_mem s0x s0y S hS
    · intro cc _
      rw [hm]
      rfl
    · intro i q _
      simp [Wiring.ports]
  · rintro ⟨r, ⟨-, hlook, -⟩, -⟩
    have h0 := hlook i0
    change [word.eval (envAt L (merge L (minusOneAt (i0 + 1)) r) (qrAt i0) i0),
      (xIn s0x).eval (envAt L (merge L (minusOneAt (i0 + 1)) r) (qrAt i0) i0),
      (yIn s0y twoInv).eval (envAt L (merge L (minusOneAt (i0 + 1)) r) (qrAt i0) i0)] ∈
      sinsemillaTable S at h0
    rw [word_bad L i0 hi1 r] at h0
    obtain ⟨w, hw, hweq⟩ := h0
    simp only [List.cons.injEq] at hweq
    exact hF w hw hweq.1.symm

/-- **So the corollary fails without confinement**, for Zuring's constraint system. -/
theorem nonInterference_fails (s0x s0y twoInv : F) (S : ℕ → F × F) (hS : S 0 = (s0x, s0y))
    (hF : ∀ w : ℕ, w < 1024 → (w : F) ≠ 1024)
    (L : Layout F) {P : ℕ} (W : Wiring P) (i0 : ℤ) (hi0 : i0 ∉ L.active)
    (hi1 : i0 + 1 ∉ L.cells) (p : Fin P)
    (hother : ∀ q, q ≠ p → W.portCell q ≠ (ACC, i0 + 1)) :
    ¬ ∃ Pred : (Fin P → F) → Prop,
        (∀ h, (runtime s0x s0y twoInv S).Accepts L W (qrAt i0) h ↔ Pred (W.ports h)) ∧
          ∀ v v' : Fin P → F, (∀ q, q ≠ p → v q = v' q) → (Pred v ↔ Pred v') := by
  rintro ⟨Pred, hP, hind⟩
  obtain ⟨-, -, hagree, hacc, hnacc⟩ :=
    depends_on_host_without_confinement s0x s0y twoInv S hS hF L W i0 hi0 hi1 p hother
  exact hnacc ((hP _).2 ((hind _ _ hagree).1 ((hP _).1 hacc)))

end Zuring

end DeltaLean
