import DeltaLean.RuntimeHalo2

/-!
# The key, as key generation makes it

`RuntimeHalo2.lean` composes halo2's proved soundness into the runtime's for the measured
system, given four facts about the key: its copy permutation joins the runtime's copies, its
switch columns are the layout's, its generator table's rows are the table's, and its usable rows
hold the runtime's region. Conservativity (`HostSound.lean`) needs a fifth: the measured key's
copy permutation keeps each cycle of Orchard's within one of its own. Each is a fact about what
key generation computes from the circuit's layout. This file derives all five from one
hypothesis, that the key is what key generation makes of the exported layout.

* `Joined`, `CopyPerm`: key generation's copy permutation for a list of copies. halo2's
  `permutation::keygen::Assembly::copy` merges the two cells' cycles at each copy, so the cycles
  are the classes of the cells the copies join.
* `CopyPerm.joins`: a copy's two cells are in one cycle. `CopyPerm.refine`: fewer copies give
  finer cycles, which is conservativity's copy refinement.
* `Export.Zuring.KeyOf`: the measured key and Orchard's copy permutation as key generation makes
  them from the exported layout: the domain's size, both copy permutations, the switch columns and
  the generator table. The layout and the copies are exported from the Rust code
  (`zuring-runtime/tests/export_lean.rs`), which checks the table's rows against the layout.
* `Export.Zuring.runtime_knowledgeSound_key` and `Export.Zuring.orchard_knowledgeSound_key`: the
  measured system's results with `KeyOf` in place of those five hypotheses, for Orchard's own
  Sinsemilla generators (`genS`).
-/

open Classical
open Polynomial
open Zcash.Arithmetic (Fp)

noncomputable section

namespace DeltaLean

variable {F : Type*} [Field F] {m : ℕ}

/-! ## Key generation's copy permutation -/

/-- The cells a list of copies joins: the equivalence relation the copies generate. -/
inductive Joined (cps : List ((Col m × ℕ) × (Col m × ℕ))) : Col m × ℕ → Col m × ℕ → Prop
  | copy {a b : Col m × ℕ} : (a, b) ∈ cps → Joined cps a b
  | refl (a : Col m × ℕ) : Joined cps a a
  | symm {a b : Col m × ℕ} : Joined cps a b → Joined cps b a
  | trans {a b c : Col m × ℕ} : Joined cps a b → Joined cps b c → Joined cps a c

/-- More copies join more cells. -/
theorem Joined.mono {cps cps' : List ((Col m × ℕ) × (Col m × ℕ))} (h : ∀ p ∈ cps, p ∈ cps')
    {a b : Col m × ℕ} (hj : Joined cps a b) : Joined cps' a b := by
  induction hj with
  | copy hp => exact .copy (h _ hp)
  | refl a => exact .refl a
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

omit [Field F] in
/-- A cell of the permutation, as its column and row. -/
def cellOf (B : CS F m) {u : ℕ} (x : PermCell B u) : Col m × ℕ :=
  (permCol B x.1, x.2)

omit [Field F] in
/-- **Key generation's copy permutation for the copies `cps`**: its cycles are the classes of the
cells the copies join. halo2's key generation builds it so (`permutation::keygen::Assembly::copy`
merges the two cells' cycles), and the key's `σ` polynomials encode it (`Index.Copies`). -/
def CopyPerm (B : CS F m) {u : ℕ} (σ : Equiv.Perm (PermCell B u))
    (cps : List ((Col m × ℕ) × (Col m × ℕ))) : Prop :=
  ∀ x y : PermCell B u, σ.SameCycle x y ↔ Joined cps (cellOf B x) (cellOf B y)

omit [Field F] in
theorem permCol_of_getElem (B : CS F m) {k : ℕ} (hk : k < B.perm.flatten.length) :
    permCol B k = B.perm.flatten[k] := by
  rw [permCol, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

omit [Field F] in
/-- **A copy's two cells are joined** by key generation's copy permutation, when both are usable
cells of the permutation. -/
theorem CopyPerm.joins {B : CS F m} {u : ℕ} {σ : Equiv.Perm (PermCell B u)}
    {cps : List ((Col m × ℕ) × (Col m × ℕ))} (hσ : CopyPerm B σ cps) {a b : Col m} {i j : ℕ}
    (hab : ((a, i), (b, j)) ∈ cps) (ha : a ∈ B.perm.flatten) (hb : b ∈ B.perm.flatten)
    (hi : i < u) (hj : j < u) : Joins B σ a i b j := by
  obtain ⟨ka, hka, hka'⟩ := List.getElem_of_mem ha
  obtain ⟨kb, hkb, hkb'⟩ := List.getElem_of_mem hb
  have hpa : permCol B ka = a := by rw [permCol_of_getElem B hka, hka']
  have hpb : permCol B kb = b := by rw [permCol_of_getElem B hkb, hkb']
  refine ⟨(⟨ka, hka⟩, ⟨i, hi⟩), (⟨kb, hkb⟩, ⟨j, hj⟩), (hσ _ _).2 ?_, hpa, rfl, hpb, rfl⟩
  show Joined cps (permCol B ka, i) (permCol B kb, j)
  rw [hpa, hpb]
  exact .copy hab

omit [Field F] in
/-- **Fewer copies, finer cycles.** If `A`'s copies are among `B`'s, and `e` maps `A`'s
permutation cells to `B`'s cells in the same column and row, then key generation's copy
permutation for `B` keeps each cycle of `A`'s within one of its own: the copy refinement of
`halo2Rel_host`. -/
theorem CopyPerm.refine {A B : CS F m} {uA uB : ℕ} {σA : Equiv.Perm (PermCell A uA)}
    {σB : Equiv.Perm (PermCell B uB)} {cpsA cpsB : List ((Col m × ℕ) × (Col m × ℕ))}
    (hA : CopyPerm A σA cpsA) (hB : CopyPerm B σB cpsB) (hsub : ∀ p ∈ cpsA, p ∈ cpsB)
    (e : PermCell A uA → PermCell B uB) (hcol : ∀ x, permCol B (e x).1 = permCol A x.1)
    (hrow : ∀ x, ((e x).2 : ℕ) = x.2) :
    ∀ x y, σA.SameCycle x y → σB.SameCycle (e x) (e y) := by
  intro x y hxy
  have he : ∀ x, cellOf B (e x) = cellOf A x := fun x => by simp only [cellOf, hcol, hrow]
  rw [hB, he, he]
  exact ((hA x y).1 hxy).mono hsub

/-! ## The measured key -/

namespace Export.Zuring

/-- The generator `S_i` of Orchard's Sinsemilla table, as the key's table holds it on row `i`
(`sinsemillaS`, exported). -/
def genS (i : ℕ) : Fp × Fp := sinsemillaS.getD i (0, 0)

/-- Row `i` of the key's generator table, as key generation fills it: `(i, S_i)` below
`tableRows`, then row 0's values (the table padding of `fill_from_row`). -/
def tableRow (i : ℕ) : List Fp :=
  if i < tableRows then [(i : Fp), (genS i).1, (genS i).2] else [0, (genS 0).1, (genS 0).2]

/-- **The measured key and Orchard's copy permutation, as key generation makes them** from the
exported layout:
* its domain has `2^k` rows;
* the measured system's copy permutation is key generation's for every copy its synthesis makes
  (`copies`), and Orchard's for every copy stock Orchard's makes (`Orchard.copies`);
* the runtime's switch columns hold the layout's values (`KeyLayout`);
* the generator table's columns hold `tableRow` on the usable rows. -/
structure KeyOf (I : Index Fp) (σA : Equiv.Perm (PermCell orchard (usableRows orchard I)))
    (σB : Equiv.Perm (PermCell cs (usableRows cs I))) : Prop where
  domain : I.n = 2 ^ k
  orchardPerm : CopyPerm orchard σA Orchard.copies
  perm : CopyPerm cs σB copies
  switches : KeyLayout I layout readFixed readSel
  table : ∀ i < usableRows cs I, [(I.fixed tableIdx).eval (I.omega ^ i),
    (I.fixed tableX).eval (I.omega ^ i), (I.fixed tableY).eval (I.omega ^ i)] = tableRow i

/-- The measured system's copies, compared with `==`: `List.beq` recurses in tail position, so
the kernel walks the 3,167 copies without nesting. -/
theorem copies_beq : (copies == Orchard.copies ++ runtimeCopies) = true := by
  decide +kernel

/-- **The measured system's copies are stock Orchard's, then the runtime's.** -/
theorem copies_eq : copies = Orchard.copies ++ runtimeCopies :=
  beq_iff_eq.1 copies_beq

/-- The runtime's copies are between cells of the permutation, on the first 2042 rows. -/
theorem runtimeCopies_cells : runtimeCopies.all (fun s => decide (s.1.1 ∈ perm.flatten) &&
    decide (s.2.1 ∈ perm.flatten) && decide (s.1.2 < 2042) && decide (s.2.2 < 2042)) = true := by
  decide +kernel

/-- The table's columns are the ones the runtime's lookup reads (`runtime_lookups`), and its
rows before the padding are Sinsemilla's 1024. -/
theorem table_columns : tableIdx = 0 ∧ tableX = 1 ∧ tableY = 2 ∧ tableRows = 1024 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The table's first generator is `S_0`. -/
theorem genS_zero : genS 0 = (s0x, s0y) :=
  rfl

theorem usableRows_of_domain (I : Index Fp) (h : I.n = 2 ^ k) : usableRows cs I = 2042 := by
  unfold usableRows
  rw [h]
  rfl

namespace KeyOf

variable {I : Index Fp} {σA : Equiv.Perm (PermCell orchard (usableRows orchard I))}
  {σB : Equiv.Perm (PermCell cs (usableRows cs I))}

/-- The key's usable rows hold the runtime's region. -/
theorem rows (hkey : KeyOf I σA σB) : runtimeRows.2 ≤ usableRows cs I := by
  rw [usableRows_of_domain I hkey.domain]
  decide

/-- **The key's copy permutation joins the copies the runtime's region makes.** -/
theorem runtimeJoins (hkey : KeyOf I σA σB) :
    ∀ s ∈ runtimeCopies, Joins cs σB s.1.1 s.1.2 s.2.1 s.2.2 := by
  intro s hs
  have hu := usableRows_of_domain I hkey.domain
  have hc := List.all_eq_true.1 runtimeCopies_cells s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨ha, hb⟩, hi⟩, hj⟩ := hc
  have hmem : s ∈ copies := by rw [copies_eq]; exact List.mem_append_right _ hs
  obtain ⟨⟨a, i⟩, ⟨b, j⟩⟩ := s
  exact hkey.perm.joins hmem ha hb (by rw [hu]; exact hi) (by rw [hu]; exact hj)

/-- **Conservativity's copy refinement**: the measured key's copy permutation keeps each cycle of
Orchard's within one of its own, since Orchard's copies are among the measured system's
(`copies_eq`). -/
theorem refine (hA : CopyPerm orchard σA Orchard.copies) (hB : CopyPerm cs σB copies) :
    ∀ x y, σA.SameCycle x y → σB.SameCycle (cellMap I x) (cellMap I y) :=
  CopyPerm.refine hA hB (fun p hp => by rw [copies_eq]; exact List.mem_append_left _ hp)
    (cellMap I) (cellMap_col I) (fun _ => rfl)

/-- **The key's generator table holds Sinsemilla's rows**: every usable row of its table columns
is `(i, S_i)` for some `i < 1024`. -/
theorem tableRows_mem (hkey : KeyOf I σA σB) :
    ∀ i < usableRows cs I, [(I.fixed 0).eval (I.omega ^ i), (I.fixed 1).eval (I.omega ^ i),
      (I.fixed 2).eval (I.omega ^ i)] ∈ DeltaLean.Zuring.sinsemillaTable genS := by
  intro i hi
  rw [show [(I.fixed 0).eval (I.omega ^ i), (I.fixed 1).eval (I.omega ^ i),
      (I.fixed 2).eval (I.omega ^ i)] = tableRow i from hkey.table i hi]
  unfold tableRow
  split_ifs with h
  · exact ⟨i, h, rfl⟩
  · exact ⟨0, by decide, by simp⟩

/-- **Zuring's runtime is placed in the measured key**, from `KeyOf` and halo2's `Index.Rows`. -/
theorem halo2Runtime (hkey : KeyOf I σA σB) (inst : ℕ → Fp[X]) (hR : I.Rows (usableRows cs I)) :
    Halo2Runtime cs (runtime (DeltaLean.Zuring.sinsemillaTable genS) slotCopies) layout wiring I
      inst σB :=
  Export.Zuring.halo2Runtime genS genS_zero I inst σB hkey.runtimeJoins hkey.switches
    hkey.tableRows_mem hkey.rows hR

end KeyOf

/-- **Orchard's constraints hold in the measured system, for every program, from the key.**
`orchard_knowledgeSound` with its copy refinement derived: both copy permutations are key
generation's for the exported copies. -/
theorem orchard_knowledgeSound_key (I : Index Fp) (inst : ℕ → Fp[X])
    (σA : Equiv.Perm (PermCell orchard (usableRows orchard I)))
    (σB : Equiv.Perm (PermCell cs (usableRows cs I)))
    (hA : CopyPerm orchard σA Orchard.copies) (hB : CopyPerm cs σB copies)
    (hD : I.Degrees) (hR : I.Rows (usableRows cs I)) (hC : I.Copies cs (usableRows cs I) σB)
    (hinst : ∀ c, (inst c).natDegree < I.n) :
    KnowledgeSound (acceptFork cs I inst) (fun P => ∀ φ, Halo2Rel orchard I inst σA φ P.advice)
      (fun P => P.Bounded I.n I.d) (halo2Error cs I) :=
  orchard_knowledgeSound I inst σA σB (KeyOf.refine hA hB) hD hR hC hinst

/-- **The measured system is knowledge-sound for Orchard and the program, from the key.**
`runtime_knowledgeSound` with the facts about the key derived from `KeyOf`, for Orchard's own
generator table: the fork's verifier for the measured key accepts, except on a `halo2Error cs I`
fraction of the challenges, only bounded provers whose advice satisfies stock Orchard's
constraints, with every program, and whose program, if confined to the runtime's rows, accepts
the advice's port values. The hypotheses are that the key is key generation's for the exported
layout (`KeyOf`) and halo2's requirements on the key and the instance (`hD`, `hR`, `hC`,
`hinst`). -/
theorem runtime_knowledgeSound_key (I : Index Fp) (inst : ℕ → Fp[X])
    (σA : Equiv.Perm (PermCell orchard (usableRows orchard I)))
    (σB : Equiv.Perm (PermCell cs (usableRows cs I))) (hkey : KeyOf I σA σB)
    (hD : I.Degrees) (hR : I.Rows (usableRows cs I)) (hC : I.Copies cs (usableRows cs I) σB)
    (hinst : ∀ c, (inst c).natDegree < I.n) :
    KnowledgeSound (acceptFork cs I inst)
      (fun P => (∀ j i, i ∉ layout.active → hiddenRows I (usableRows cs I) P.hidden j i = 0) →
        (∀ φ, Halo2Rel orchard I inst σA φ P.advice) ∧
          (runtime (DeltaLean.Zuring.sinsemillaTable genS) slotCopies).ProgAccepts layout wiring
            (hiddenRows I (usableRows cs I) P.hidden) (wiring.ports (rowsOf I P.advice)))
      (fun P => P.Bounded I.n I.d) (halo2Error cs I) :=
  runtime_knowledgeSound genS genS_zero I inst σA σB (KeyOf.refine hkey.orchardPerm hkey.perm)
    hkey.runtimeJoins hkey.switches hkey.tableRows_mem hkey.rows hD hR hC hinst

end Export.Zuring

end DeltaLean
