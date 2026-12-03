import DeltaLean.Export.Basic
import DeltaLean.Export.Orchard
import DeltaLean.Export.Zuring
import DeltaLean.Export.ZuringPrivate
import DeltaLean.Export.ZuringAdvice
import DeltaLean.Export.Toy
import DeltaLean.Runtime
import DeltaLean.ZK.Fork

/-!
# The model's hypotheses, checked on the real constraint systems

The constraint systems in `DeltaLean/Export/` are exported from the Rust code: the measured system
(Orchard with runtime v2, `Zuring`), stock Orchard configured by the fork (`Orchard`), the
two-sided-privacy and ablation variants (`ZuringPrivate`, `ZuringAdvice`), and the toy host of
the runtime engine (`Toy`). Every check below is a kernel computation (`decide +kernel`) on them;
none evaluates field arithmetic, and none uses `native_decide`.

**(K1)–(K3) and `CS.WF`** hold for every exported system (`cs_K1`, …, `cs_WF`), as the fork's
keygen said (`keygen`), so `fork_knowledgeSound_halo2` and `props_knowledgeSound_halo2` apply to
the real systems (`Zuring.fork_knowledgeSound`, `Zuring.props_knowledgeSound`,
`Toy.fork_knowledgeSound`).

**Conservativity** (`Zuring.conservative`): stock Orchard's gates and lookups are, unchanged, the
measured system's first ones, its permutation columns are the measured system's, and the usable
rows are the same; Orchard reads no hidden column. So any witness, with any program, in the
measured system's relation is in Orchard's relation, given that the measured system's copy
permutation keeps each cycle of Orchard's within one of its own (a hypothesis about the keys).

**The runtime** (`Zuring.runtime`, `Toy.runtime`) is read off the export: the gates after the
host's and the inputs of the lookups after the host's. It passes `Runtime.wf`, and it is the hand
transcription of `DeltaLean/Runtime.lean` (`Zuring.runtime_gates`, `Zuring.runtime_lookups`,
`Toy.gates_eq`, `Toy.lookups_eq`), with Orchard's own `S_0` and `1/2`, and with the model's
`q_flex`, `q_hash`, slot selectors and `s_start` renumbered as in the real system.
Non-interference follows for the exported runtimes (`Zuring.nonInterference`,
`Toy.nonInterference`).

**The layout** (`Zuring.layout`, `Zuring.wiring`), from the key's own assembly: the runtime's
switches are on only on the flex rows and the slot, the runtime's copies are the hand
transcription's tail copies, flex row `r` holds port `r mod 9`, and a guard row separates
Orchard from the runtime. So `Zuring.nonInterference_layout` has hypotheses about the program
alone.

**Zero knowledge**: the number of queries of every advice column and halo2's `blinding_factors()`
computed on the exported system are Rust's (`Zuring.advRots_card`, `Zuring.blindingFactors_eq`),
so `ZK.forkShape_enough` and `ZK.fork_programHiding` hold with the real `t`
(`Zuring.forkShape_enough`, `Zuring.programHiding`).
-/

open Polynomial Finset
open Zcash.Arithmetic (Fp)

namespace DeltaLean.Export

/-! ## The toy host -/

namespace Toy

theorem cs_K1 : K1 cs := CS.K1_of_k1b (by decide +kernel)
theorem cs_K2 : K2 cs := CS.K2_of_k2b (by decide +kernel)
theorem cs_K3 : K3 cs := CS.K3_of_k3b (by decide +kernel)
theorem cs_WF : cs.WF := CS.WF_of_wfb (by decide +kernel)

/-- The fork's keygen accepted the system. -/
theorem keygen : keygenAccepts = true := rfl

/-- The fork's PIOP is knowledge-sound for the toy host. -/
theorem fork_knowledgeSound (I : Index Fp) (inst : ℕ → Fp[X])
    (σ : Equiv.Perm (PermCell cs (usableRows cs I))) (hD : I.Degrees)
    (hR : I.Rows (usableRows cs I)) (hC : I.Copies cs (usableRows cs I) σ)
    (hinst : ∀ c, (inst c).natDegree < I.n) :
    KnowledgeSound (acceptFork cs I inst) (fun P => Halo2Rel cs I inst σ P.hidden P.advice)
      (fun P => P.Bounded I.n I.d) (halo2Error cs I) :=
  fork_knowledgeSound_halo2 cs cs_K1 cs_K2 cs_K3 cs_WF I inst σ hD hR hC hinst

open Classical in
/-- Theorem (Property arguments) for the toy host. -/
theorem props_knowledgeSound (I : Index Fp) (inst : ℕ → Fp[X])
    (σ : Equiv.Perm (PermCell cs (usableRows cs I))) (hDeg : I.Degrees)
    (hR : I.Rows (usableRows cs I)) (hC : I.Copies cs (usableRows cs I) σ)
    (hinst : ∀ c, (inst c).natDegree < I.n) (K D : ℕ) (props : ℕ → Property Fp 24)
    (P : PProver Fp 24) (hP : ∀ βp, (P.toProver βp).Bounded I.n I.d)
    (hD : ∀ βp, ∀ k < K, ((props k).poly I.omega P.hidden βp (P.quot βp k)).natDegree ≤ D) :
    ((univ.filter fun ω : PChal Fp => acceptProps cs I inst K props P ω ∧
        ¬ (Halo2Rel cs I inst σ P.hidden (P.rest ω.1.1).advice ∧
          ∀ k < K, (props k).Holds I.omega P.hidden ω.1.1)).card : ℝ) ≤
      halo2Error cs I * Fintype.card (PChal Fp) + (K + K * D) * Fintype.card (Fp × Chal Fp) :=
  props_knowledgeSound_halo2 cs cs_K1 cs_K2 cs_K3 cs_WF I inst σ hDeg hR hC hinst K D props P
    hP hD

/-- The model's selector 4 (`s_start`) in the toy system's numbering. -/
def modelSel (s : ℕ) : ℕ := if s = 4 then sStart else s

/-- **The toy host's gates are the hand transcription's flex gates**, with `s_start`
renumbered. -/
theorem gates_eq : gates = DeltaLean.Engine.flexGates.map (Expr.relabel id modelSel) := by
  decide +kernel

/-- Its lookup is the hand transcription's range-word lookup, into its table column. -/
theorem lookups_eq : lookups = [⟨[DeltaLean.Engine.word], [.fixed 25 0]⟩] := by decide +kernel

/-- The toy host's runtime, read off the export: the gates and lookup inputs after the host's
(the host adds none), switched on by `q_flex` and `s_start`. Its ports come from instance cells,
and it makes no other copy. -/
def runtime : Runtime Fp 24 where
  gates := gates.drop hostGates
  switches := [.fixed qFlex, .selector sStart]
  inputs := (lookups.drop hostLookups).flatMap Lookup.inputs
  table := DeltaLean.Engine.rangeTable
  copies := []
  portCol := port
  kp := kp

theorem runtime_wf : runtime.wf = true := by decide +kernel

theorem runtime_inputs : runtime.inputs = [DeltaLean.Engine.word] := by
  have h : lookups.drop hostLookups = [⟨[DeltaLean.Engine.word], [.fixed 25 0]⟩] := lookups_eq
  show (lookups.drop hostLookups).flatMap Lookup.inputs = _
  simp [h]

theorem runtime_base : runtime.inputs.map Expr.cwhz = [(0 : Fp)].map some := by
  rw [runtime_inputs]
  exact DeltaLean.Engine.runtime_base

/-- **Non-interference for the toy host**, with confinement. -/
theorem nonInterference (L : Layout Fp) {P : ℕ} (W : Wiring P) (hpl : runtime.Placed L)
    (φ : Fin 24 → ℤ → Fp) (hconf : ∀ j i, i ∉ L.active → φ j i = 0) (p : Fin P)
    (hkp : ∀ i, W.portAt i = some p → φ kp i = 0) :
    ∃ Pred : (Fin P → Fp) → Prop,
      (∀ h, runtime.Accepts L W φ h ↔ Pred (W.ports h)) ∧
        ∀ v v' : Fin P → Fp, (∀ q, q ≠ p → v q = v' q) → (Pred v ↔ Pred v') :=
  DeltaLean.nonInterference runtime L W runtime_wf hpl [0] runtime_base
    DeltaLean.Engine.zero_mem_rangeTable φ hconf p hkp

/-- The rows where each fixed column is 1, from the key's assembly. -/
def fixedRows (c : ℕ) : List (ℕ × ℕ) := if c = qFlex then qFlexRows else []

/-- The rows where each selector is on. -/
def selRows (s : ℕ) : List (ℕ × ℕ) := if s = sStart then sStartRows else []

/-- The toy host's layout: the flex rows are active, and they and the row after are the runtime's
cells. -/
def layout : Layout Fp := rangeLayout fixedRows selRows [(0, flexRows)] [(0, flexRows + 1)]

/-- The layout facts hold for the toy host's layout. -/
theorem placed : runtime.Placed layout :=
  placed_of_placedb _ _ _ _ _ (by decide +kernel)

end Toy

/-! ## The measured system: Orchard and Zuring -/

namespace Zuring

theorem cs_K1 : K1 cs := CS.K1_of_k1b (by decide +kernel)
theorem cs_K2 : K2 cs := CS.K2_of_k2b (by decide +kernel)
theorem cs_K3 : K3 cs := CS.K3_of_k3b (by decide +kernel)
theorem cs_WF : cs.WF := CS.WF_of_wfb (by decide +kernel)

/-- The fork's keygen accepted the system. -/
theorem keygen : keygenAccepts = true := rfl

/-- **The fork's PIOP is knowledge-sound for the measured system**: `fork_knowledgeSound_halo2`
for the exported constraint system, whose (K1)–(K3) and `CS.WF` are checked above. -/
theorem fork_knowledgeSound (I : Index Fp) (inst : ℕ → Fp[X])
    (σ : Equiv.Perm (PermCell cs (usableRows cs I))) (hD : I.Degrees)
    (hR : I.Rows (usableRows cs I)) (hC : I.Copies cs (usableRows cs I) σ)
    (hinst : ∀ c, (inst c).natDegree < I.n) :
    KnowledgeSound (acceptFork cs I inst) (fun P => Halo2Rel cs I inst σ P.hidden P.advice)
      (fun P => P.Bounded I.n I.d) (halo2Error cs I) :=
  fork_knowledgeSound_halo2 cs cs_K1 cs_K2 cs_K3 cs_WF I inst σ hD hR hC hinst

open Classical in
/-- **Theorem (Property arguments) for the measured system**: `props_knowledgeSound_halo2` for
the exported constraint system. -/
theorem props_knowledgeSound (I : Index Fp) (inst : ℕ → Fp[X])
    (σ : Equiv.Perm (PermCell cs (usableRows cs I))) (hDeg : I.Degrees)
    (hR : I.Rows (usableRows cs I)) (hC : I.Copies cs (usableRows cs I) σ)
    (hinst : ∀ c, (inst c).natDegree < I.n) (K D : ℕ) (props : ℕ → Property Fp 24)
    (P : PProver Fp 24) (hP : ∀ βp, (P.toProver βp).Bounded I.n I.d)
    (hD : ∀ βp, ∀ k < K, ((props k).poly I.omega P.hidden βp (P.quot βp k)).natDegree ≤ D) :
    ((univ.filter fun ω : PChal Fp => acceptProps cs I inst K props P ω ∧
        ¬ (Halo2Rel cs I inst σ P.hidden (P.rest ω.1.1).advice ∧
          ∀ k < K, (props k).Holds I.omega P.hidden ω.1.1)).card : ℝ) ≤
      halo2Error cs I * Fintype.card (PChal Fp) + (K + K * D) * Fintype.card (Fp × Chal Fp) :=
  props_knowledgeSound_halo2 cs cs_K1 cs_K2 cs_K3 cs_WF I inst σ hDeg hR hC hinst K D props P
    hP hD

/-! ### Conservativity -/

/-- Stock Orchard, as a constraint system with the measured system's 24 hidden columns, none of
which it reads. -/
abbrev orchard : CS Fp 24 := Orchard.cs

/-- Orchard's gate polynomials are the measured system's first ones, unchanged. -/
theorem orchard_gates : gates.take hostGates = Orchard.gates := by decide +kernel

/-- Orchard's lookups are the measured system's first ones, unchanged. -/
theorem orchard_lookups : lookups.take hostLookups = Orchard.lookups := by decide +kernel

/-- The permutation's columns, and its sets, are Orchard's. -/
theorem orchard_perm : perm = Orchard.perm := by decide +kernel

/-- The same last usable row: the runtime adds no advice query to any column. -/
theorem orchard_lastRot : orchard.lastRot = cs.lastRot := rfl

/-- Orchard reads no hidden column. -/
theorem orchard_hiddenFree : orchard.hiddenFree = true := by decide +kernel

theorem orchard_gates_mem : ∀ g ∈ orchard.gates, g ∈ cs.gates := by
  intro g hg
  have h : g ∈ gates.take hostGates := by rw [orchard_gates]; exact hg
  exact List.mem_of_mem_take h

theorem orchard_lookups_mem : ∀ l ∈ orchard.lookups, l ∈ cs.lookups := by
  intro l hl
  have h : l ∈ lookups.take hostLookups := by rw [orchard_lookups]; exact hl
  exact List.mem_of_mem_take h

theorem perm_length : orchard.perm.flatten.length = cs.perm.flatten.length := by
  show (Orchard.perm (m := 24)).flatten.length = perm.flatten.length
  rw [orchard_perm]

theorem usableRows_eq (I : Index Fp) : usableRows orchard I = usableRows cs I := rfl

/-- A cell of Orchard's permutation as a cell of the measured system's: the same column and row. -/
def cellMap (I : Index Fp) (x : PermCell orchard (usableRows orchard I)) :
    PermCell cs (usableRows cs I) :=
  (Fin.cast perm_length x.1, Fin.cast (usableRows_eq I) x.2)

theorem cellMap_col (I : Index Fp) (x : PermCell orchard (usableRows orchard I)) :
    permCol cs (cellMap I x).1 = permCol orchard x.1 := by
  simp only [permCol, cellMap, Fin.val_cast]
  rw [show cs.perm = orchard.perm from orchard_perm]

/-- **Conservativity for the measured system** (paper eq. (1)). If the measured system's copy
permutation `σB` keeps each cycle of Orchard's `σA` within one of its own, then any witness in the
measured system's relation, with any program `φ` in the hidden columns, is in Orchard's relation
(with any hidden columns: Orchard reads none). Both relations are taken with the measured
system's key `I`, which holds Orchard's fixed and selector columns. -/
theorem conservative (I : Index Fp) (inst : ℕ → Fp[X])
    (σA : Equiv.Perm (PermCell orchard (usableRows orchard I)))
    (σB : Equiv.Perm (PermCell cs (usableRows cs I)))
    (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (cellMap I x) (cellMap I y))
    (φ : Fin 24 → Fp[X]) (advice : ℕ → Fp[X]) (h : Halo2Rel cs I inst σB φ advice)
    (φ' : Fin 24 → Fp[X]) : Halo2Rel orchard I inst σA φ' advice :=
  (halo2Rel_hidden orchard orchard_hiddenFree I inst σA φ φ' advice).1
    (halo2Rel_of_extends orchard cs orchard_gates_mem orchard_lookups_mem orchard_lastRot I inst
      σA σB (cellMap I) (cellMap_col I) (fun _ => rfl) hσ φ advice h)

/-! ### The runtime, and the hand transcription -/

/-- The model's fixed columns 0 and 1 (`q_flex`, `q_hash`) in the real numbering. -/
def modelFixed (c : ℕ) : ℕ := [qFlex, qHash].getD c c

/-- The model's selectors 0–4 (`s_init`, `s_word`, `s_last`, `s_final`, `s_start`) in the real
numbering. -/
def modelSel (s : ℕ) : ℕ := [sInit, sWord, sLast, sFinal, sStart].getD s s

/-- **The runtime's gates are the hand transcription's**: the gate polynomials after Orchard's are
`Engine.flexGates` and `Zuring.slotGates` of `DeltaLean/Runtime.lean`, with `q_flex`, `q_hash` and
the selectors renumbered as in the real system. -/
theorem runtime_gates : gates.drop hostGates =
    (DeltaLean.Engine.flexGates ++ DeltaLean.Zuring.slotGates).map
      (Expr.relabel modelFixed modelSel) := by
  decide +kernel

/-- **The runtime's lookup is the hand transcription's**: the one lookup after Orchard's has the
inputs `Engine.word`, `Zuring.xIn` and `Zuring.yIn` at Orchard's `S_0` and `1/2`, renumbered, and
looks up Orchard's table columns. -/
theorem runtime_lookups : lookups.drop hostLookups =
    [⟨[DeltaLean.Engine.word, DeltaLean.Zuring.xIn s0x, DeltaLean.Zuring.yIn s0y twoInv].map
      (Expr.relabel modelFixed modelSel), [.fixed 0 0, .fixed 1 0, .fixed 2 0]⟩] := by
  decide +kernel

/-- Those are the table columns of Orchard's own Sinsemilla lookups. -/
theorem runtime_table : (lookups.take hostLookups).any
    (fun l => l.table == [.fixed 0 0, .fixed 1 0, .fixed 2 0]) = true := by
  decide +kernel

/-- The runtime reads no fixed column but `q_flex` and `q_hash`, and no selector but the slot's
and `s_start`: a layout's other columns don't matter to it. -/
theorem runtime_reads : ((gates.drop hostGates) ++ (lookups.drop hostLookups).flatMap Lookup.inputs).all
    (Expr.readsOnly (fun c => c == qFlex || c == qHash)
      (fun s => s == sInit || s == sWord || s == sLast || s == sFinal || s == sStart)) = true := by
  decide +kernel

/-- The runtime's copies among its own cells: those of its region that don't write a PORT cell. -/
def slotCopies : List ((ℕ × ℤ) × (ℕ × ℤ)) :=
  runtimeCopies.filterMap fun cc =>
    match cc with
    | ((.advice a, i), (.advice b, j)) =>
      if b = port then none else some ((a, (i : ℤ)), (b, (j : ℤ)))
    | _ => none

/-- **The tail copies are the hand transcription's.** -/
theorem slotCopies_eq : slotCopies = DeltaLean.Zuring.tailCopies := by decide +kernel

/-- Zuring's runtime, read off the export: the gates and lookup inputs after Orchard's, switched on
by `q_flex`, the slot's selectors and `s_start`, with lookup table `T` and copies `copies`. -/
def runtime (T : Set (List Fp)) (copies : List ((ℕ × ℤ) × (ℕ × ℤ))) : Runtime Fp 24 where
  gates := gates.drop hostGates
  switches := [.fixed qFlex, .selector sInit, .selector sWord, .selector sLast, .selector sFinal,
    .selector sStart]
  inputs := (lookups.drop hostLookups).flatMap Lookup.inputs
  table := T
  copies := copies
  portCol := port
  kp := kp

/-- **The runtime passes the structural checks** non-interference needs. -/
theorem runtime_wf (T : Set (List Fp)) : (runtime T slotCopies).wf = true := by
  have h : (runtime T slotCopies).wf = (runtime ∅ slotCopies).wf := rfl
  rw [h]
  decide +kernel

theorem runtime_inputs (T : Set (List Fp)) (c : List ((ℕ × ℤ) × (ℕ × ℤ))) :
    (runtime T c).inputs = [DeltaLean.Engine.word, DeltaLean.Zuring.xIn s0x,
      DeltaLean.Zuring.yIn s0y twoInv].map (Expr.relabel modelFixed modelSel) := by
  show (lookups.drop hostLookups).flatMap Lookup.inputs = _
  simp [runtime_lookups]

theorem runtime_base (T : Set (List Fp)) (c : List ((ℕ × ℤ) × (ℕ × ℤ))) :
    (runtime T c).inputs.map Expr.cwhz = [0, s0x, s0y].map some := by
  rw [runtime_inputs, List.map_map]
  have h : Expr.cwhz ∘ Expr.relabel (F := Fp) (m := 24) modelFixed modelSel = Expr.cwhz :=
    funext (Expr.cwhz_relabel modelFixed modelSel)
  rw [h]
  exact DeltaLean.Zuring.runtime_base s0x s0y twoInv fun _ => (0, 0)

/-- **Non-interference for the measured system's runtime**, with confinement, for any layout
satisfying the layout facts: `Zuring.nonInterference_zuring` for the exported runtime. -/
theorem nonInterference (S : ℕ → Fp × Fp) (hS : S 0 = (s0x, s0y)) (L : Layout Fp) {P : ℕ}
    (W : Wiring P) (hpl : (runtime (DeltaLean.Zuring.sinsemillaTable S) slotCopies).Placed L)
    (φ : Fin 24 → ℤ → Fp) (hconf : ∀ j i, i ∉ L.active → φ j i = 0) (p : Fin P)
    (hkp : ∀ i, W.portAt i = some p → φ kp i = 0) :
    ∃ Pred : (Fin P → Fp) → Prop,
      (∀ h, (runtime (DeltaLean.Zuring.sinsemillaTable S) slotCopies).Accepts L W φ h ↔
        Pred (W.ports h)) ∧
        ∀ v v' : Fin P → Fp, (∀ q, q ≠ p → v q = v' q) → (Pred v ↔ Pred v') :=
  DeltaLean.nonInterference _ L W (runtime_wf _) hpl _ (runtime_base _ _)
    (DeltaLean.Zuring.base_mem s0x s0y S hS) φ hconf p hkp

/-! ### The layout, from the key's assembly -/

/-- The rows where each of the runtime's fixed switches is 1. -/
def fixedRows (c : ℕ) : List (ℕ × ℕ) :=
  if c = qFlex then qFlexRows else if c = qHash then qHashRows else []

/-- The rows where each of the runtime's selectors is on. -/
def selRows (s : ℕ) : List (ℕ × ℕ) :=
  if s = sInit then sInitRows else if s = sWord then sWordRows else
    if s = sLast then sLastRows else if s = sFinal then sFinalRows else
      if s = sStart then sStartRows else []

/-- The active rows: the flex rows and the Sinsemilla slot. -/
def activeRows : List (ℕ × ℕ) := [(flexStart, flexStart + flexRows), (hashStart, hashFinal + 1)]

/-- The runtime's cells: from the first flex row to the row after the slot's final row. -/
def cellRows : List (ℕ × ℕ) := [(flexStart, hashFinal + 2)]

/-- The measured system's layout, for the runtime's switches. -/
def layout : Layout Fp := rangeLayout fixedRows selRows activeRows cellRows

/-- **The layout facts hold**: every switch of the runtime is on only on the flex rows and the
slot, and the runtime's copies stay among its cells. -/
theorem placed (T : Set (List Fp)) : (runtime T slotCopies).Placed layout := by
  apply placed_of_placedb
  have h : placedb (runtime T slotCopies) fixedRows selRows activeRows cellRows =
      placedb (runtime ∅ slotCopies) fixedRows selRows activeRows cellRows := rfl
  rw [h]
  decide +kernel

/-- **The guard row.** The host's cells end at `hostMaxRow`, the runtime's start at `flexStart`,
and a row is free between them. Every host gate has a selector factor (so it is off below its
cells' rows' end) and reads at most one row ahead, so no host gate reads a runtime cell. -/
theorem guard : hostMaxRow + 1 < flexStart ∧ runtimeRows.1 = flexStart ∧
    (gates.take hostGates).all (fun g => g.rotLe 1 && g.hasSel) = true := by
  decide +kernel

/-- The cell copied into the PORT cell of row `i`, if the runtime makes such a copy. -/
def portSource (i : ℕ) : Option (Col 24 × ℕ) :=
  (runtimeCopies.find? fun cc => cc.2 == ((.advice port : Col 24), i)).map Prod.fst

/-- Port `q`'s host cell: the advice cell copied into flex row `q`'s PORT cell. -/
def portCellN (q : ℕ) : ℕ × ℕ :=
  match portSource (flexStart + q) with
  | some (.advice c, row) => (c, row)
  | _ => (0, 0)

/-- **Flex row `r` holds port `r mod 9`**: for every flex row `r`, the runtime copies port
`r % 9`'s host cell, an advice cell, into its PORT cell. -/
theorem port_wiring : ∀ r < flexRows, portSource (flexStart + r) =
    some (.advice (portCellN (r % ports)).1, (portCellN (r % ports)).2) := by
  decide +kernel

/-- The port wiring: flex row `flexStart + r` holds port `r % 9`, whose host cell is
`portCellN (r % 9)` (`port_wiring`). -/
def wiring : Wiring ports where
  portAt i := if (flexStart : ℤ) ≤ i ∧ i < flexStart + flexRows then
    some ⟨(i - flexStart).toNat % ports, Nat.mod_lt _ (by decide)⟩ else none
  portCell q := ((portCellN q).1, ((portCellN q).2 : ℤ))

/-- **Non-interference for the measured system, with its layout and port wiring.** The layout
and the wiring are the key's, so the hypotheses are about the program alone: it is confined to
the runtime's rows, and `k_p` vanishes on every flex row holding port `p`. -/
theorem nonInterference_layout (S : ℕ → Fp × Fp) (hS : S 0 = (s0x, s0y)) (φ : Fin 24 → ℤ → Fp)
    (hconf : ∀ j i, i ∉ layout.active → φ j i = 0) (p : Fin ports)
    (hkp : ∀ i, wiring.portAt i = some p → φ kp i = 0) :
    ∃ Pred : (Fin ports → Fp) → Prop,
      (∀ h, (runtime (DeltaLean.Zuring.sinsemillaTable S) slotCopies).Accepts layout wiring φ h ↔
        Pred (wiring.ports h)) ∧
        ∀ v v' : Fin ports → Fp, (∀ q, q ≠ p → v q = v' q) → (Pred v ↔ Pred v') :=
  nonInterference S hS layout wiring (placed _) φ hconf p hkp

/-! ### Zero knowledge: halo2's blinding rule with the real `t` -/

/-- The rotations at which the model's `CS.advRots` sees each advice column queried are as many
as Rust's `num_advice_queries`. -/
theorem advRots_card :
    (List.range numAdvice).map (fun c => (cs.advRots c).card) = numAdviceQueries := by
  decide +kernel

theorem maxAdvQueries_eq : ZK.maxAdvQueries cs numAdvice = 3 := by decide +kernel

/-- **halo2's `t` for the measured system**: `ZK.blindingFactors` of the exported system is Rust's
`blinding_factors()`. -/
theorem blindingFactors_eq : ZK.blindingFactors cs numAdvice = blindingFactors := by
  decide +kernel

/-- **halo2's rule with the real `t`**: every blinded polynomial of a proof of the measured system
has at least as many blinding rows as points where it is revealed. -/
theorem forkShape_enough {n : ℕ} {ιP : Type*} (fp : ZK.ForkParams Fp (ZK.FPoly cs numAdvice) ιP)
    (hn : blindingFactors + 1 ≤ n) (i : ZK.FPoly cs numAdvice) :
    ((ZK.forkShape cs numAdvice n blindingFactors fp).revealed i).card ≤
      ((ZK.forkShape cs numAdvice n blindingFactors fp).blind i).card := by
  have h := ZK.blindingFactors_ok cs numAdvice
  rw [blindingFactors_eq] at h
  exact ZK.forkShape_enough cs numAdvice n blindingFactors fp h.1 h.2 hn i

open Classical in
/-- **Program hiding for the measured system**: `fork_programHiding` for the exported system,
with the domain at least Rust's `t + 1` rows. -/
theorem programHiding {ιP : Type*} [Fintype ιP] {n K nh : ℕ} {G : Type*} [AddCommGroup G]
    [Module Fp G] (fp : ZK.ForkParams Fp (ZK.FPoly cs numAdvice) ιP)
    (hω : IsPrimitiveRoot fp.ω n) (hn : blindingFactors + 1 ≤ n) (hx : fp.x ^ n ≠ 1)
    (hx₃ : fp.x₃ ^ n ≠ 1) (hxx : fp.x ≠ fp.x₃)
    (key : ZK.ForkKey (ZK.forkShape cs numAdvice n (ZK.blindingFactors cs numAdvice) fp) 24 K)
    (g : ℕ → G) {W : G} (hW : Function.Bijective fun b : Fp => b • W)
    (fd fd' : ZK.ForkData (ZK.forkShape cs numAdvice n (ZK.blindingFactors cs numAdvice) fp) 24 K nh)
    (v : ZK.View (ZK.forkShape cs numAdvice n (ZK.blindingFactors cs numAdvice) fp)
      (ZK.ComIdx 24 K nh numAdvice cs.lookups.length cs.perm.length) G) :
    (univ.filter fun ρ => ZK.forkView g W key fd ρ = v).card =
      (univ.filter fun ρ => ZK.forkView g W key fd' ρ = v).card :=
  ZK.fork_programHiding cs numAdvice fp hω (by rw [blindingFactors_eq]; exact hn) hx hx₃ hxx key g
    hW fd fd' v

end Zuring

/-! ## Stock Orchard and the variants -/

namespace Orchard

/-- Stock Orchard, with no hidden column. -/
abbrev cs0 : CS Fp 0 := cs

theorem cs_K1 : K1 cs0 := CS.K1_of_k1b (by decide +kernel)
theorem cs_K2 : K2 cs0 := CS.K2_of_k2b (by decide +kernel)
theorem cs_K3 : K3 cs0 := CS.K3_of_k3b (by decide +kernel)
theorem cs_WF : cs0.WF := CS.WF_of_wfb (by decide +kernel)
theorem keygen : keygenAccepts = true := rfl

theorem blindingFactors_eq : ZK.blindingFactors cs0 numAdvice = blindingFactors := by
  decide +kernel

end Orchard

namespace ZuringPrivate

theorem cs_K1 : K1 cs := CS.K1_of_k1b (by decide +kernel)
theorem cs_K2 : K2 cs := CS.K2_of_k2b (by decide +kernel)
theorem cs_K3 : K3 cs := CS.K3_of_k3b (by decide +kernel)
theorem cs_WF : cs.WF := CS.WF_of_wfb (by decide +kernel)
theorem keygen : keygenAccepts = true := rfl

/-- Orchard's gates and lookups come first, unchanged. -/
theorem orchard_prefix : gates.take hostGates = Orchard.gates ∧
    lookups.take hostLookups = Orchard.lookups := by
  decide +kernel

theorem blindingFactors_eq : ZK.blindingFactors cs numAdvice = blindingFactors := by
  decide +kernel

end ZuringPrivate

namespace ZuringAdvice

/-- The ablation, with no hidden column. -/
abbrev cs0 : CS Fp 0 := cs

theorem cs_K1 : K1 cs0 := CS.K1_of_k1b (by decide +kernel)
theorem cs_K2 : K2 cs0 := CS.K2_of_k2b (by decide +kernel)
theorem cs_K3 : K3 cs0 := CS.K3_of_k3b (by decide +kernel)
theorem cs_WF : cs0.WF := CS.WF_of_wfb (by decide +kernel)
theorem keygen : keygenAccepts = true := rfl

/-- Orchard's gates and lookups come first, unchanged. -/
theorem orchard_prefix : (gates (m := 0)).take hostGates = Orchard.gates ∧
    (lookups (m := 0)).take hostLookups = Orchard.lookups := by
  decide +kernel

theorem blindingFactors_eq : ZK.blindingFactors cs0 numAdvice = blindingFactors := by
  decide +kernel

end ZuringAdvice

end DeltaLean.Export
