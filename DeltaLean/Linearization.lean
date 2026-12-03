import Mathlib

/-!
# Expressions, linear forms, and Lemma (Linearization)

`Expr F m` mirrors halo2's `Expression<F>` as the delta fork uses it. The fork keeps hidden
fixed columns among halo2's fixed columns; here a query of hidden column `j` (its position among
the hidden columns) at rotation `r` is the leaf `hidden j r`. Three more leaves name the
polynomials of halo2's own arguments, so that its permutation and lookup constraints are
expressions too (`DeltaLean/Halo2.lean`):

* `known k`: a polynomial the verifier evaluates itself (the Lagrange polynomials, `X`, the
  permutation's σ polynomials);
* `permuted k r`: a lookup's permuted input or table column;
* `product k r`: a grand-product column.

`LinearForm`, `Expr.evalForm` and `foldForms` mirror the fork's `plonk::hidden::LinearForm`,
`evaluate_form` and the fold in `vanishing::verifier::verify_linearized`. The results:

* `Expr.evalForm_correct`: for an expression of hidden degree at most 1 that queries hidden
  columns only at rotation 0, the verifier's form is linear (no `nonlinear` flag) and its value
  at the hidden evaluations is the expression's value;
* `foldForms_correct`: the same for the fold of a list of constraints with `y`;
* `linearization`: the paper's Lemma (Linearization). The form's coefficients don't depend on the
  hidden columns, and for *every* assignment of them, the form's value is halo2's folded
  constraint value.
-/

open Finset

noncomputable section

namespace DeltaLean

/-- A constraint expression over the field `F`, with `m` hidden columns. -/
inductive Expr (F : Type*) (m : ℕ) where
  | const : F → Expr F m
  | selector : ℕ → Expr F m
  | fixed : ℕ → ℤ → Expr F m
  | advice : ℕ → ℤ → Expr F m
  | inst : ℕ → ℤ → Expr F m
  | hidden : Fin m → ℤ → Expr F m
  | known : ℕ → Expr F m
  | permuted : ℕ → ℤ → Expr F m
  | product : ℕ → ℤ → Expr F m
  | neg : Expr F m → Expr F m
  | add : Expr F m → Expr F m → Expr F m
  | mul : Expr F m → Expr F m → Expr F m
  | scale : Expr F m → F → Expr F m

/-- The value of every query at the evaluation point; rotation `r` means the point `x ω^r`. -/
structure Env (F : Type*) (m : ℕ) where
  selector : ℕ → F
  fixed : ℕ → ℤ → F
  advice : ℕ → ℤ → F
  inst : ℕ → ℤ → F
  hidden : Fin m → ℤ → F
  known : ℕ → F
  permuted : ℕ → ℤ → F
  product : ℕ → ℤ → F

variable {F : Type*} [Field F] {m : ℕ}

/-- `ρ` with hidden column `j` replaced by `h j`, at every rotation. -/
def Env.withHidden (ρ : Env F m) (h : Fin m → F) : Env F m :=
  { ρ with hidden := fun j _ => h j }

namespace Expr

/-- Evaluation, as halo2's verifier computes a constraint from known evaluations. -/
def eval (ρ : Env F m) : Expr F m → F
  | .const c => c
  | .selector s => ρ.selector s
  | .fixed c r => ρ.fixed c r
  | .advice c r => ρ.advice c r
  | .inst c r => ρ.inst c r
  | .hidden j r => ρ.hidden j r
  | .known k => ρ.known k
  | .permuted k r => ρ.permuted k r
  | .product k r => ρ.product k r
  | .neg a => -(a.eval ρ)
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ
  | .scale a c => a.eval ρ * c

/-- Degree in the hidden columns, as the fork's keygen computes it (`check_hidden_columns`):
1 for a hidden query, the maximum over a sum, the sum over a product. -/
def hdeg : Expr F m → ℕ
  | .const _ => 0
  | .selector _ => 0
  | .fixed _ _ => 0
  | .advice _ _ => 0
  | .inst _ _ => 0
  | .hidden _ _ => 1
  | .known _ => 0
  | .permuted _ _ => 0
  | .product _ _ => 0
  | .neg a => a.hdeg
  | .add a b => max a.hdeg b.hdeg
  | .mul a b => a.hdeg + b.hdeg
  | .scale a _ => a.hdeg

/-- Every hidden query is at rotation 0 (K2). -/
def rot0 : Expr F m → Bool
  | .const _ => true
  | .selector _ => true
  | .fixed _ _ => true
  | .advice _ _ => true
  | .inst _ _ => true
  | .hidden _ r => decide (r = 0)
  | .known _ => true
  | .permuted _ _ => true
  | .product _ _ => true
  | .neg a => a.rot0
  | .add a b => a.rot0 && b.rot0
  | .mul a b => a.rot0 && b.rot0
  | .scale a _ => a.rot0

omit [Field F] in
/-- An expression with no hidden query passes (K2). -/
theorem rot0_of_hdeg_eq_zero : ∀ e : Expr F m, e.hdeg = 0 → e.rot0 = true := by
  intro e
  induction e with
  | const _ => intro _; rfl
  | selector _ => intro _; rfl
  | fixed _ _ => intro _; rfl
  | advice _ _ => intro _; rfl
  | inst _ _ => intro _; rfl
  | hidden _ _ => intro h; simp [hdeg] at h
  | known _ => intro _; rfl
  | permuted _ _ => intro _; rfl
  | product _ _ => intro _; rfl
  | neg a ih => intro h; simp only [hdeg] at h; simp only [rot0]; exact ih h
  | add a b iha ihb =>
    intro h
    simp only [hdeg] at h
    have ha : a.hdeg ≤ max a.hdeg b.hdeg := le_max_left _ _
    have hb : b.hdeg ≤ max a.hdeg b.hdeg := le_max_right _ _
    simp only [rot0, iha (by omega), ihb (by omega), Bool.and_self]
  | mul a b iha ihb =>
    intro h
    simp only [hdeg] at h
    simp only [rot0, iha (by omega), ihb (by omega), Bool.and_self]
  | scale a _ ih => intro h; simp only [hdeg] at h; simp only [rot0]; exact ih h

end Expr

/-- The fork's `LinearForm`: a value `k + ∑_j c_j f_j(x)` in which the hidden evaluations
`f_j(x)` stay unknown. `dep` says whether a hidden column reached the value (in Rust,
`!terms.is_empty()`); `nonlinear` that two values depending on hidden columns were multiplied,
which keygen rules out and the verifier rejects. -/
structure LinearForm (F : Type*) (m : ℕ) where
  k : F
  c : Fin m → F
  dep : Bool
  nonlinear : Bool

namespace LinearForm

/-- A known value (Rust `LinearForm::constant`). -/
def const (a : F) : LinearForm F m := ⟨a, 0, false, false⟩

/-- Hidden column `j` at `x` (Rust `LinearForm::variable`). -/
def var (j : Fin m) : LinearForm F m := ⟨0, Pi.single j 1, true, false⟩

/-- Rust `Add`. -/
def add (a b : LinearForm F m) : LinearForm F m :=
  ⟨a.k + b.k, a.c + b.c, a.dep || b.dep, a.nonlinear || b.nonlinear⟩

/-- Rust `Neg`. -/
def neg (a : LinearForm F m) : LinearForm F m := ⟨-a.k, -a.c, a.dep, a.nonlinear⟩

/-- Rust `Mul<F>`: multiplication by a known scalar. -/
def smul (a : LinearForm F m) (s : F) : LinearForm F m :=
  ⟨a.k * s, fun j => a.c j * s, a.dep, a.nonlinear⟩

/-- Rust `Mul`: if one side has no hidden column, scale the other by its constant; otherwise the
product isn't linear, and only the flag survives. -/
def mul (a b : LinearForm F m) : LinearForm F m :=
  if b.dep = false then ⟨a.k * b.k, fun j => a.c j * b.k, a.dep, a.nonlinear || b.nonlinear⟩
  else if a.dep = false then ⟨b.k * a.k, fun j => b.c j * a.k, b.dep, b.nonlinear || a.nonlinear⟩
  else ⟨a.k * b.k, 0, false, true⟩

/-- The value once the hidden evaluations `h` are known. -/
def val (a : LinearForm F m) (h : Fin m → F) : F := a.k + ∑ j, a.c j * h j

theorem mul_of_right {a b : LinearForm F m} (hb : b.dep = false) :
    a.mul b = ⟨a.k * b.k, fun j => a.c j * b.k, a.dep, a.nonlinear || b.nonlinear⟩ := by
  rw [mul, if_pos hb]

theorem mul_of_left {a b : LinearForm F m} (hb : ¬ b.dep = false) (ha : a.dep = false) :
    a.mul b = ⟨b.k * a.k, fun j => b.c j * a.k, b.dep, b.nonlinear || a.nonlinear⟩ := by
  rw [mul, if_neg hb, if_pos ha]

@[simp] theorem val_const (a : F) (h : Fin m → F) : (const a : LinearForm F m).val h = a := by
  simp [val, const]

@[simp] theorem val_var (j : Fin m) (h : Fin m → F) : (var j : LinearForm F m).val h = h j := by
  simp [val, var, Pi.single_apply]

@[simp] theorem val_add (a b : LinearForm F m) (h : Fin m → F) :
    (a.add b).val h = a.val h + b.val h := by
  simp only [val, add, Pi.add_apply, add_mul, sum_add_distrib]
  ring

@[simp] theorem val_neg (a : LinearForm F m) (h : Fin m → F) : a.neg.val h = -a.val h := by
  simp only [val, neg, Pi.neg_apply, neg_mul, sum_neg_distrib]
  ring

@[simp] theorem val_smul (a : LinearForm F m) (s : F) (h : Fin m → F) :
    (a.smul s).val h = a.val h * s := by
  simp only [val, smul, add_mul, sum_mul]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- A form no hidden column reached is its constant. -/
theorem val_of_c {a : LinearForm F m} (hc : a.c = 0) (h : Fin m → F) : a.val h = a.k := by
  simp [val, hc]

end LinearForm

namespace Expr

/-- The fork's `evaluate_form`: every query of a hidden column becomes the variable for that
column, whatever its rotation (keygen checks hidden columns are queried only at rotation 0), and
every other query becomes its value. -/
def evalForm (ρ : Env F m) : Expr F m → LinearForm F m
  | .const c => LinearForm.const c
  | .selector s => LinearForm.const (ρ.selector s)
  | .fixed c r => LinearForm.const (ρ.fixed c r)
  | .advice c r => LinearForm.const (ρ.advice c r)
  | .inst c r => LinearForm.const (ρ.inst c r)
  | .hidden j _ => LinearForm.var j
  | .known k => LinearForm.const (ρ.known k)
  | .permuted k r => LinearForm.const (ρ.permuted k r)
  | .product k r => LinearForm.const (ρ.product k r)
  | .neg a => (a.evalForm ρ).neg
  | .add a b => (a.evalForm ρ).add (b.evalForm ρ)
  | .mul a b => (a.evalForm ρ).mul (b.evalForm ρ)
  | .scale a s => (a.evalForm ρ).smul s

/-- The verifier's form uses no evaluation of any hidden column. -/
theorem evalForm_withHidden (ρ : Env F m) (h : Fin m → F) :
    ∀ e : Expr F m, e.evalForm (ρ.withHidden h) = e.evalForm ρ := by
  intro e
  induction e with
  | const _ => rfl
  | selector _ => rfl
  | fixed _ _ => rfl
  | advice _ _ => rfl
  | inst _ _ => rfl
  | hidden _ _ => rfl
  | known _ => rfl
  | permuted _ _ => rfl
  | product _ _ => rfl
  | neg a ih => simp only [evalForm, ih]
  | add a b iha ihb => simp only [evalForm, iha, ihb]
  | mul a b iha ihb => simp only [evalForm, iha, ihb]
  | scale a s ih => simp only [evalForm, ih]

/-- A form that no hidden column reached has no coefficients. -/
theorem evalForm_c_of_dep (ρ : Env F m) :
    ∀ e : Expr F m, (e.evalForm ρ).dep = false → (e.evalForm ρ).c = 0 := by
  intro e
  induction e with
  | const _ => intro _; rfl
  | selector _ => intro _; rfl
  | fixed _ _ => intro _; rfl
  | advice _ _ => intro _; rfl
  | inst _ _ => intro _; rfl
  | hidden _ _ => intro h; simp [evalForm, LinearForm.var] at h
  | known _ => intro _; rfl
  | permuted _ _ => intro _; rfl
  | product _ _ => intro _; rfl
  | neg a ih =>
    intro h
    simp only [evalForm, LinearForm.neg] at h ⊢
    rw [ih h, neg_zero]
  | add a b iha ihb =>
    intro h
    simp only [evalForm, LinearForm.add, Bool.or_eq_false_iff] at h ⊢
    rw [iha h.1, ihb h.2, add_zero]
  | mul a b iha ihb =>
    intro h
    simp only [evalForm] at h ⊢
    by_cases hb : (b.evalForm ρ).dep = false
    · rw [LinearForm.mul_of_right hb] at h ⊢
      have ha := iha h
      funext j
      simp [ha]
    · by_cases ha : (a.evalForm ρ).dep = false
      · rw [LinearForm.mul_of_left hb ha] at h
        exact absurd h hb
      · rw [LinearForm.mul, if_neg hb, if_neg ha]
  | scale a s ih =>
    intro h
    simp only [evalForm, LinearForm.smul] at h ⊢
    funext j
    simp [ih h]

/-- An expression without hidden queries gives a form no hidden column reached. -/
theorem evalForm_dep_of_hdeg (ρ : Env F m) :
    ∀ e : Expr F m, e.hdeg = 0 → (e.evalForm ρ).dep = false := by
  intro e
  induction e with
  | const _ => intro _; rfl
  | selector _ => intro _; rfl
  | fixed _ _ => intro _; rfl
  | advice _ _ => intro _; rfl
  | inst _ _ => intro _; rfl
  | hidden _ _ => intro h; simp [hdeg] at h
  | known _ => intro _; rfl
  | permuted _ _ => intro _; rfl
  | product _ _ => intro _; rfl
  | neg a ih =>
    intro h
    simp only [hdeg] at h
    simp only [evalForm, LinearForm.neg]
    exact ih h
  | add a b iha ihb =>
    intro h
    simp only [hdeg] at h
    have ha : a.hdeg ≤ max a.hdeg b.hdeg := le_max_left _ _
    have hb : b.hdeg ≤ max a.hdeg b.hdeg := le_max_right _ _
    simp only [evalForm, LinearForm.add, iha (by omega), ihb (by omega), Bool.or_self]
  | mul a b iha ihb =>
    intro h
    simp only [hdeg] at h
    simp only [evalForm]
    rw [LinearForm.mul_of_right (ihb (by omega))]
    exact iha (by omega)
  | scale a _ ih =>
    intro h
    simp only [hdeg] at h
    simp only [evalForm, LinearForm.smul]
    exact ih h

/-- **The fork's forms are exact.** For an expression of hidden degree at most 1 (K1) that
queries hidden columns only at rotation 0 (K2), the verifier's form is linear, and its value at
the hidden evaluations `f_j(x)` is the expression's value. -/
theorem evalForm_correct (ρ : Env F m) :
    ∀ e : Expr F m, e.hdeg ≤ 1 → e.rot0 = true →
      (e.evalForm ρ).nonlinear = false ∧
        e.eval ρ = (e.evalForm ρ).val (fun j => ρ.hidden j 0) := by
  intro e
  induction e with
  | const _ => intro _ _; exact ⟨rfl, by simp [evalForm, eval]⟩
  | selector _ => intro _ _; exact ⟨rfl, by simp [evalForm, eval]⟩
  | fixed _ _ => intro _ _; exact ⟨rfl, by simp [evalForm, eval]⟩
  | advice _ _ => intro _ _; exact ⟨rfl, by simp [evalForm, eval]⟩
  | inst _ _ => intro _ _; exact ⟨rfl, by simp [evalForm, eval]⟩
  | hidden j r =>
    intro _ hr
    simp only [rot0, decide_eq_true_eq] at hr
    subst hr
    exact ⟨rfl, by simp [evalForm, eval]⟩
  | known _ => intro _ _; exact ⟨rfl, by simp [evalForm, eval]⟩
  | permuted _ _ => intro _ _; exact ⟨rfl, by simp [evalForm, eval]⟩
  | product _ _ => intro _ _; exact ⟨rfl, by simp [evalForm, eval]⟩
  | neg a ih =>
    intro hd hr
    simp only [hdeg] at hd
    simp only [rot0] at hr
    obtain ⟨h1, h2⟩ := ih hd hr
    refine ⟨h1, ?_⟩
    simp only [eval, evalForm, LinearForm.val_neg, h2]
  | add a b iha ihb =>
    intro hd hr
    simp only [hdeg] at hd
    simp only [rot0, Bool.and_eq_true] at hr
    have ha : a.hdeg ≤ max a.hdeg b.hdeg := le_max_left _ _
    have hb : b.hdeg ≤ max a.hdeg b.hdeg := le_max_right _ _
    obtain ⟨ha1, ha2⟩ := iha (by omega) hr.1
    obtain ⟨hb1, hb2⟩ := ihb (by omega) hr.2
    refine ⟨?_, ?_⟩
    · simp [evalForm, LinearForm.add, ha1, hb1]
    · simp only [eval, evalForm, LinearForm.val_add, ha2, hb2]
  | mul a b iha ihb =>
    intro hd hr
    simp only [hdeg] at hd
    simp only [rot0, Bool.and_eq_true] at hr
    obtain ⟨ha1, ha2⟩ := iha (by omega) hr.1
    obtain ⟨hb1, hb2⟩ := ihb (by omega) hr.2
    simp only [eval, evalForm]
    by_cases hbd : (b.evalForm ρ).dep = false
    · have hc := evalForm_c_of_dep ρ b hbd
      rw [LinearForm.mul_of_right hbd]
      refine ⟨by simp [ha1, hb1], ?_⟩
      rw [ha2, hb2, LinearForm.val_of_c hc]
      simp only [LinearForm.val, add_mul, sum_mul]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    · have hbne : b.hdeg ≠ 0 := fun h0 => hbd (evalForm_dep_of_hdeg ρ b h0)
      have had : a.hdeg = 0 := by omega
      have hadep := evalForm_dep_of_hdeg ρ a had
      have hc := evalForm_c_of_dep ρ a hadep
      rw [LinearForm.mul_of_left hbd hadep]
      refine ⟨by simp [ha1, hb1], ?_⟩
      rw [ha2, hb2, LinearForm.val_of_c hc]
      simp only [LinearForm.val, mul_add, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun j _ => by ring
  | scale a s ih =>
    intro hd hr
    simp only [hdeg] at hd
    simp only [rot0] at hr
    obtain ⟨h1, h2⟩ := ih hd hr
    refine ⟨h1, ?_⟩
    simp only [eval, evalForm, LinearForm.val_smul, h2]

end Expr

/-- halo2's fold of the constraint values with `y` (`h_eval * y + v`): `∑_i y^{N-1-i} g_i`. -/
def foldY (y : F) (vs : List F) : F := vs.foldl (fun acc v => acc * y + v) 0

/-- The fork's fold of the constraint forms with `y` (`acc * y + v`, in `verify_linearized`). -/
def foldForms (y : F) (fs : List (LinearForm F m)) : LinearForm F m :=
  fs.foldl (fun acc f => (acc.smul y).add f) (LinearForm.const 0)

theorem foldl_forms (y : F) (h : Fin m → F) :
    ∀ (fs : List (LinearForm F m)) (acc : LinearForm F m),
      acc.nonlinear = false → (∀ f ∈ fs, f.nonlinear = false) →
      (fs.foldl (fun acc f => (acc.smul y).add f) acc).nonlinear = false ∧
        (fs.foldl (fun acc f => (acc.smul y).add f) acc).val h =
          (fs.map fun f => f.val h).foldl (fun acc v => acc * y + v) (acc.val h)
  | [], acc, hacc, _ => ⟨hacc, rfl⟩
  | f :: fs, acc, hacc, hfs => by
    simp only [List.foldl_cons, List.map_cons]
    have hf : f.nonlinear = false := hfs f (by simp)
    have hstep : ((acc.smul y).add f).nonlinear = false := by
      simp [LinearForm.add, LinearForm.smul, hacc, hf]
    have := foldl_forms y h fs ((acc.smul y).add f) hstep (fun g hg => hfs g (by simp [hg]))
    rw [LinearForm.val_add, LinearForm.val_smul] at this
    exact this

/-- The fork's fold of linear constraints is linear, and its value is halo2's fold. -/
theorem foldForms_correct (ρ : Env F m) (y : F) (gs : List (Expr F m))
    (hgs : ∀ g ∈ gs, g.hdeg ≤ 1 ∧ g.rot0 = true) :
    (foldForms y (gs.map (Expr.evalForm ρ))).nonlinear = false ∧
      (foldForms y (gs.map (Expr.evalForm ρ))).val (fun j => ρ.hidden j 0) =
        foldY y (gs.map (Expr.eval ρ)) := by
  have hf : ∀ f ∈ gs.map (Expr.evalForm ρ), f.nonlinear = false := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    exact (Expr.evalForm_correct ρ g (hgs g hg).1 (hgs g hg).2).1
  obtain ⟨h1, h2⟩ :=
    foldl_forms y (fun j => ρ.hidden j 0) (gs.map (Expr.evalForm ρ)) (LinearForm.const 0) rfl hf
  refine ⟨h1, ?_⟩
  rw [foldForms, h2, foldY, LinearForm.val_const, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g hg
  exact ((Expr.evalForm_correct ρ g (hgs g hg).1 (hgs g hg).2).2).symm

/-- **Lemma (Linearization).** Let every constraint satisfy (K1) and (K2). The verifier's folded
form `K + ∑_j c_j f_j(x)` is computed without any evaluation of a hidden column (its
coefficients are the same whatever the hidden columns hold), it is linear, and for *every*
assignment `h` of the hidden columns its value is halo2's folded constraint value
`∑_i y^i g_i(x)` under that assignment. -/
theorem linearization (ρ : Env F m) (y : F) (gs : List (Expr F m))
    (hgs : ∀ g ∈ gs, g.hdeg ≤ 1 ∧ g.rot0 = true) (h : Fin m → F) :
    foldForms y (gs.map (Expr.evalForm (ρ.withHidden h))) = foldForms y (gs.map (Expr.evalForm ρ)) ∧
      (foldForms y (gs.map (Expr.evalForm ρ))).nonlinear = false ∧
      (foldForms y (gs.map (Expr.evalForm ρ))).val h =
        foldY y (gs.map (Expr.eval (ρ.withHidden h))) := by
  have hsame : gs.map (Expr.evalForm (ρ.withHidden h)) = gs.map (Expr.evalForm ρ) :=
    List.map_congr_left fun g _ => Expr.evalForm_withHidden ρ h g
  obtain ⟨h1, h2⟩ := foldForms_correct (ρ.withHidden h) y gs hgs
  rw [hsame] at h1 h2
  exact ⟨by rw [hsame], h1, h2⟩

end DeltaLean
