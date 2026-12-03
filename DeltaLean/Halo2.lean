import DeltaLean.Linearization

/-!
# halo2's constraint system and the key-generation checks (K1)–(K3)

The verifier of halo2 (zcash/halo2 0.4) folds three families of constraint polynomials with the
challenge `y`, in this order (`plonk::verifier`):

1. every polynomial of every custom gate;
2. the permutation argument's constraints (`permutation::verifier::expressions`);
3. each lookup argument's five constraints (`lookup::verifier::lookup_expressions`).

`constraints cs θ β γ` builds that list as expressions. Gates come from the circuit; the other
two families are built here from the circuit's permutation columns and lookups exactly as the
verifier builds them, with the argument polynomials as `known`, `permuted` and `product` leaves:

* `known 0, 1, 2` are `ℓ_0`, `ℓ_last`, `ℓ_blind`; `known 3` is `X`; `known (4 + i)` is `σ_i`;
* permutation set `s` has grand product `product (2s)`;
* lookup `k` has grand product `product (2k+1)`, permuted input `permuted (2k)` and permuted
  table `permuted (2k+1)`.

(K1)–(K3) are the fork's keygen checks (`ConstraintSystem::check_hidden_columns`). The result of
this file, `constraints_linear`, is the sentence of the paper after (K3): under the three checks,
*every* constraint the verifier folds, including the permutation's and the lookups' own, has
hidden degree at most 1 and queries hidden columns only at rotation 0.
-/

open Finset

noncomputable section

namespace DeltaLean

variable {F : Type*} [Field F] {m : ℕ}

/-- A column of halo2's permutation argument (an equality-enabled column). -/
inductive Col (m : ℕ) where
  | advice : ℕ → Col m
  | fixed : ℕ → Col m
  | inst : ℕ → Col m
  | hidden : Fin m → Col m

namespace Col

/-- The column at the current row. -/
def query : Col m → Expr F m
  | .advice c => Expr.advice c 0
  | .fixed c => Expr.fixed c 0
  | .inst c => Expr.inst c 0
  | .hidden j => Expr.hidden j 0

/-- Whether the column is hidden. -/
def isHidden : Col m → Bool
  | .hidden _ => true
  | _ => false

omit [Field F] in
theorem hdeg_query (c : Col m) (h : c.isHidden = false) : (c.query : Expr F m).hdeg = 0 := by
  cases c <;> simp_all [query, isHidden, Expr.hdeg]

end Col

/-- A lookup argument: the input expressions must form a row of the table expressions. -/
structure Lookup (F : Type*) (m : ℕ) where
  inputs : List (Expr F m)
  table : List (Expr F m)

/-- A constraint system as halo2's verifier uses it. `perm` lists the permutation's columns in
its sets (chunks of `degree - 2` columns), `lastRot` is the rotation of the last usable row,
`-(blinding_factors + 1)`, and `delta` is halo2's `DELTA`. -/
structure CS (F : Type*) (m : ℕ) where
  gates : List (Expr F m)
  perm : List (List (Col m))
  lookups : List (Lookup F m)
  lastRot : ℤ
  delta : F

namespace Expr

/-- `ℓ_0(X)`. -/
def l0 : Expr F m := .known 0
/-- `ℓ_last(X)`. -/
def lLast : Expr F m := .known 1
/-- `ℓ_blind(X)`. -/
def lBlind : Expr F m := .known 2
/-- `X`. -/
def xId : Expr F m := .known 3
/-- `σ_i(X)`. -/
def sigma (i : ℕ) : Expr F m := .known (4 + i)
/-- `a - b`. -/
def sub (a b : Expr F m) : Expr F m := .add a (.neg b)
/-- `1`. -/
def one : Expr F m := .const 1
/-- `1 - (ℓ_last + ℓ_blind)`: one exactly on the usable rows. -/
def active : Expr F m := sub one (.add lLast lBlind)

end Expr

/-- halo2's compression of a list of expressions with `θ`: `acc * θ + e` from 0 (`Mul<F>`). -/
def compress (θ : F) (es : List (Expr F m)) : Expr F m :=
  es.foldl (fun acc e => Expr.add (Expr.scale acc θ) e) (Expr.const 0)

/-- The five constraints of lookup `k` (`lookup_expressions`). -/
def lookupConstraints (θ β γ : F) (k : ℕ) (l : Lookup F m) : List (Expr F m) :=
  let z : ℤ → Expr F m := fun r => Expr.product (2 * k + 1) r
  let a' : ℤ → Expr F m := fun r => Expr.permuted (2 * k) r
  let s' : ℤ → Expr F m := fun r => Expr.permuted (2 * k + 1) r
  let left : Expr F m :=
    Expr.mul (Expr.mul (z 1) (Expr.add (a' 0) (Expr.const β))) (Expr.add (s' 0) (Expr.const γ))
  let right : Expr F m :=
    Expr.mul (Expr.mul (Expr.add (compress θ l.inputs) (Expr.const β))
      (Expr.add (compress θ l.table) (Expr.const γ))) (z 0)
  [Expr.mul Expr.l0 (Expr.sub Expr.one (z 0)),
   Expr.mul Expr.lLast (Expr.sub (Expr.mul (z 0) (z 0)) (z 0)),
   Expr.mul (Expr.sub left right) Expr.active,
   Expr.mul Expr.l0 (Expr.sub (a' 0) (s' 0)),
   Expr.mul (Expr.mul (Expr.sub (a' 0) (s' 0)) (Expr.sub (a' 0) (a' (-1)))) Expr.active]

/-- All lookups' constraints, numbering the lookups from `k`. -/
def lookupsConstraints (θ β γ : F) : ℕ → List (Lookup F m) → List (Expr F m)
  | _, [] => []
  | k, l :: ls => lookupConstraints θ β γ k l ++ lookupsConstraints θ β γ (k + 1) ls

/-- `z(ωX) ∏_i (p_i(X) + β σ_{o+i}(X) + γ)` for a set whose first column is column `o`. -/
def permLeft (β γ : F) : ℕ → List (Col m) → Expr F m → Expr F m
  | _, [], acc => acc
  | o, c :: cs, acc =>
      permLeft β γ (o + 1) cs
        (Expr.mul acc (Expr.add (Expr.add c.query (Expr.scale (Expr.sigma o) β)) (Expr.const γ)))

/-- `z(X) ∏_i (p_i(X) + β δ^{o+i} X + γ)`. -/
def permRight (β γ δ : F) : ℕ → List (Col m) → Expr F m → Expr F m
  | _, [], acc => acc
  | o, c :: cs, acc =>
      permRight β γ δ (o + 1) cs
        (Expr.mul acc (Expr.add (Expr.add c.query (Expr.scale Expr.xId (β * δ ^ o))) (Expr.const γ)))

/-- One product constraint per set `s`, whose first column is column `o`. -/
def permSets (β γ δ : F) : ℕ → ℕ → List (List (Col m)) → List (Expr F m)
  | _, _, [] => []
  | s, o, cols :: rest =>
      Expr.mul (Expr.sub (permLeft β γ o cols (Expr.product (2 * s) 1))
          (permRight β γ δ o cols (Expr.product (2 * s) 0))) Expr.active
        :: permSets β γ δ (s + 1) (o + cols.length) rest

/-- The permutation argument's constraints (`permutation::verifier::expressions`): the first
product starts at 1, the last ends in {0, 1}, consecutive sets chain, and each set's product. -/
def permConstraints (cs : CS F m) (β γ : F) : List (Expr F m) :=
  let n := cs.perm.length
  (if n = 0 then [] else
    [Expr.mul Expr.l0 (Expr.sub Expr.one (Expr.product 0 0)),
     Expr.mul (Expr.sub (Expr.mul (Expr.product (2 * (n - 1)) 0) (Expr.product (2 * (n - 1)) 0))
       (Expr.product (2 * (n - 1)) 0)) Expr.lLast]) ++
  (List.range (n - 1)).map (fun i =>
    Expr.mul (Expr.sub (Expr.product (2 * (i + 1)) 0) (Expr.product (2 * i) cs.lastRot)) Expr.l0) ++
  permSets β γ cs.delta 0 0 cs.perm

/-- Every constraint halo2's verifier folds with `y`, in its order. -/
def constraints (cs : CS F m) (θ β γ : F) : List (Expr F m) :=
  cs.gates ++ permConstraints cs β γ ++ lookupsConstraints θ β γ 0 cs.lookups

/-- (K1): every gate and every lookup input expression has hidden degree at most 1. -/
def K1 (cs : CS F m) : Prop :=
  (∀ g ∈ cs.gates, g.hdeg ≤ 1) ∧ ∀ l ∈ cs.lookups, ∀ e ∈ l.inputs, e.hdeg ≤ 1

/-- (K2): hidden columns are queried only at rotation 0. (Tables have no hidden query by (K3).) -/
def K2 (cs : CS F m) : Prop :=
  (∀ g ∈ cs.gates, g.rot0 = true) ∧ ∀ l ∈ cs.lookups, ∀ e ∈ l.inputs, e.rot0 = true

/-- (K3): hidden columns take no part in copy constraints (so none is a constants column, which
halo2 makes equality-enabled) and none appears in a lookup table. -/
def K3 (cs : CS F m) : Prop :=
  (∀ s ∈ cs.perm, ∀ c ∈ s, c.isHidden = false) ∧ ∀ l ∈ cs.lookups, ∀ e ∈ l.table, e.hdeg = 0

section Linear

/-- Hidden degree at most 1, hidden queries at rotation 0. -/
def Linear (e : Expr F m) : Prop := e.hdeg ≤ 1 ∧ e.rot0 = true

omit [Field F] in
theorem compress_linear (θ : F) :
    ∀ (es : List (Expr F m)) (acc : Expr F m), Linear acc → (∀ e ∈ es, Linear e) →
      Linear (es.foldl (fun acc e => Expr.add (Expr.scale acc θ) e) acc)
  | [], acc, hacc, _ => hacc
  | e :: es, acc, hacc, hes => by
    simp only [List.foldl_cons]
    apply compress_linear θ es
    · have he := hes e (by simp)
      refine ⟨?_, ?_⟩
      · simp only [Expr.hdeg]
        exact max_le hacc.1 he.1
      · simp only [Expr.rot0, hacc.2, he.2, Bool.and_self]
    · exact fun g hg => hes g (by simp [hg])

omit [Field F] in
theorem compress_hdeg_zero (θ : F) :
    ∀ (es : List (Expr F m)) (acc : Expr F m), acc.hdeg = 0 → (∀ e ∈ es, e.hdeg = 0) →
      (es.foldl (fun acc e => Expr.add (Expr.scale acc θ) e) acc).hdeg = 0
  | [], acc, hacc, _ => hacc
  | e :: es, acc, hacc, hes => by
    simp only [List.foldl_cons]
    apply compress_hdeg_zero θ es
    · simp only [Expr.hdeg, hacc, hes e (by simp), max_self]
    · exact fun g hg => hes g (by simp [hg])

theorem lookupConstraints_linear (θ β γ : F) (k : ℕ) (l : Lookup F m)
    (hin : ∀ e ∈ l.inputs, Linear e) (htab : ∀ e ∈ l.table, e.hdeg = 0) :
    ∀ g ∈ lookupConstraints θ β γ k l, Linear g := by
  have hA : Linear (compress θ l.inputs) :=
    compress_linear θ l.inputs _ ⟨by simp [Expr.hdeg], rfl⟩ hin
  have hS : (compress θ l.table).hdeg = 0 :=
    compress_hdeg_zero θ l.table _ (by simp [Expr.hdeg]) htab
  have hS2 := Expr.rot0_of_hdeg_eq_zero _ hS
  obtain ⟨hA1, hA2⟩ := hA
  intro g hg
  simp only [lookupConstraints, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_⟩ <;>
    simp [Expr.hdeg, Expr.rot0, Expr.sub, Expr.l0, Expr.lLast, Expr.lBlind, Expr.one,
      Expr.active, hA1, hA2, hS, hS2]

theorem lookupsConstraints_linear (θ β γ : F) :
    ∀ (k : ℕ) (ls : List (Lookup F m)),
      (∀ l ∈ ls, ∀ e ∈ l.inputs, Linear e) → (∀ l ∈ ls, ∀ e ∈ l.table, e.hdeg = 0) →
      ∀ g ∈ lookupsConstraints θ β γ k ls, Linear g
  | _, [], _, _ => by simp [lookupsConstraints]
  | k, l :: ls, hin, htab => by
    intro g hg
    simp only [lookupsConstraints, List.mem_append] at hg
    rcases hg with hg | hg
    · exact lookupConstraints_linear θ β γ k l (hin l (by simp)) (htab l (by simp)) g hg
    · exact lookupsConstraints_linear θ β γ (k + 1) ls
        (fun l' hl' => hin l' (by simp [hl'])) (fun l' hl' => htab l' (by simp [hl'])) g hg

omit [Field F] in
theorem permLeft_hdeg (β γ : F) :
    ∀ (o : ℕ) (cols : List (Col m)) (acc : Expr F m),
      (∀ c ∈ cols, c.isHidden = false) → acc.hdeg = 0 → (permLeft β γ o cols acc).hdeg = 0
  | _, [], _, _, hacc => hacc
  | o, c :: cs, acc, hc, hacc => by
    simp only [permLeft]
    apply permLeft_hdeg β γ (o + 1) cs
    · exact fun c' hc' => hc c' (by simp [hc'])
    · have := Col.hdeg_query (F := F) c (hc c (by simp))
      simp [Expr.hdeg, Expr.sigma, this, hacc]

theorem permRight_hdeg (β γ δ : F) :
    ∀ (o : ℕ) (cols : List (Col m)) (acc : Expr F m),
      (∀ c ∈ cols, c.isHidden = false) → acc.hdeg = 0 → (permRight β γ δ o cols acc).hdeg = 0
  | _, [], _, _, hacc => hacc
  | o, c :: cs, acc, hc, hacc => by
    simp only [permRight]
    apply permRight_hdeg β γ δ (o + 1) cs
    · exact fun c' hc' => hc c' (by simp [hc'])
    · have := Col.hdeg_query (F := F) c (hc c (by simp))
      simp [Expr.hdeg, Expr.xId, this, hacc]

theorem permSets_hdeg (β γ δ : F) :
    ∀ (s o : ℕ) (sets : List (List (Col m))),
      (∀ cols ∈ sets, ∀ c ∈ cols, c.isHidden = false) →
      ∀ g ∈ permSets β γ δ s o sets, g.hdeg = 0
  | _, _, [], _ => by simp [permSets]
  | s, o, cols :: rest, hc => by
    intro g hg
    simp only [permSets, List.mem_cons] at hg
    rcases hg with rfl | hg
    · have h1 := permLeft_hdeg β γ o cols (Expr.product (2 * s) 1) (hc cols (by simp))
        (by simp [Expr.hdeg])
      have h2 := permRight_hdeg β γ δ o cols (Expr.product (2 * s) 0) (hc cols (by simp))
        (by simp [Expr.hdeg])
      simp [Expr.hdeg, Expr.sub, Expr.active, Expr.one, Expr.lLast, Expr.lBlind, h1, h2]
    · exact permSets_hdeg β γ δ (s + 1) (o + cols.length) rest
        (fun cols' h' => hc cols' (by simp [h'])) g hg

theorem permConstraints_hdeg (cs : CS F m) (h : ∀ s ∈ cs.perm, ∀ c ∈ s, c.isHidden = false)
    (β γ : F) : ∀ g ∈ permConstraints cs β γ, g.hdeg = 0 := by
  intro g hg
  simp only [permConstraints, List.mem_append, List.mem_map, List.mem_range] at hg
  rcases hg with (hg | ⟨i, _, rfl⟩) | hg
  · split_ifs at hg with hn
    · simp at hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;>
        simp [Expr.hdeg, Expr.sub, Expr.one, Expr.l0, Expr.lLast]
  · simp [Expr.hdeg, Expr.sub, Expr.l0]
  · exact permSets_hdeg β γ cs.delta 0 0 cs.perm h g hg

/-- **Every constraint the verifier folds is linear in the hidden columns.** Under (K1)–(K3),
each constraint of `constraints cs θ β γ` (gates, permutation, lookups) has hidden degree at most
1 and queries hidden columns only at rotation 0. -/
theorem constraints_linear (cs : CS F m) (h1 : K1 cs) (h2 : K2 cs) (h3 : K3 cs) (θ β γ : F) :
    ∀ g ∈ constraints cs θ β γ, g.hdeg ≤ 1 ∧ g.rot0 = true := by
  intro g hg
  simp only [constraints, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact ⟨h1.1 g hg, h2.1 g hg⟩
  · have h0 := permConstraints_hdeg cs h3.1 β γ g hg
    exact ⟨by omega, Expr.rot0_of_hdeg_eq_zero g h0⟩
  · exact lookupsConstraints_linear θ β γ 0 cs.lookups
      (fun l hl e he => ⟨h1.2 l hl e he, h2.2 l hl e he⟩) h3.2 g hg

end Linear

end DeltaLean
