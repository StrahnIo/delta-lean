import DeltaLean.Export.Checks

/-!
# The delta runtime next to a host: soundness and completeness (the paper's system)

The runtime of `NonInterference.lean`, the engine's flex rows next to a host:

* the program is the runtime's columns `φ`, and **confinement** says that every program column
  vanishes outside the runtime's active rows;
* `Runtime.RunsWith`: the host's constraints (`hostSat`, any relation) hold on a host trace, and
  the runtime's constraints hold on runtime cells next to it, its PORT cells wired to the host's
  port cells;
* `Runtime.ProgAccepts`: what the program accepts on port values.

`runtime_sound`: with confinement, a host trace and runtime cells that satisfy `RunsWith` give the
host's constraints and the program's acceptance of the trace's port values. `runtime_complete`:
whatever the program accepts on a host trace's ports, the runtime accepts next to that trace. Both
hold for every runtime that passes the syntactic checks and sits in its layout. Confinement is
needed: without it, acceptance can depend on host cells no port holds (`Runtime.lean`,
`Engine.nonInterference_fails`).

`RuntimeHalo2.lean` ties the runtime's constraints to halo2's relation for the whole system
(`Halo2Rel`), whose knowledge soundness `DeltaLean/Halo2/` proves.
-/

open Classical

noncomputable section

namespace DeltaLean

variable {F : Type*} [Field F] {m : ℕ}

/-- What program `φ` accepts on port values `v`: some runtime cells, next to an all-zero host,
satisfy the runtime's constraints, their PORT cells holding `v`. -/
def Runtime.ProgAccepts {P : ℕ} (rt : Runtime F m) (L : Layout F) (W : Wiring P)
    (φ : Fin m → ℤ → F) (v : Fin P → F) : Prop :=
  ∃ r : ℕ → ℤ → F, rt.Sat L (merge L 0 r) φ ∧ ∀ i q, W.portAt i = some q → r rt.portCol i = v q

/-- **The runtime next to a host.** The host's constraints hold on the host trace `h` for the
statement `x`, the runtime's constraints hold on the runtime cells `r` next to it, and every PORT
cell holds its port's value from the host trace. -/
def Runtime.RunsWith {X : Type*} {P : ℕ} (rt : Runtime F m) (L : Layout F) (W : Wiring P)
    (hostSat : X → (ℕ → ℤ → F) → Prop) (φ : Fin m → ℤ → F) (x : X) (h r : ℕ → ℤ → F) : Prop :=
  hostSat x h ∧ rt.Sat L (merge L h r) φ ∧
    ∀ i q, W.portAt i = some q → r rt.portCol i = W.ports h q

omit [Field F] in
/-- Two host traces merged with the same runtime cells agree on the runtime's cells. -/
theorem merge_cells (L : Layout F) (h1 h2 r : ℕ → ℤ → F) :
    ∀ c i, i ∈ L.cells → merge L h1 r c i = merge L h2 r c i :=
  fun c i hi => by simp [merge, hi]

/-- **Soundness:** with confinement, the runtime's constraints next to a host trace are the
program's on the ports. -/
theorem runtime_sound {X : Type*} {P : ℕ} (rt : Runtime F m) (L : Layout F) (W : Wiring P)
    (hostSat : X → (ℕ → ℤ → F) → Prop) (hwf : rt.wf = true) (hpl : rt.Placed L) (t0 : List F)
    (ht0 : rt.inputs.map Expr.cwhz = t0.map some) (ht0T : t0 ∈ rt.table)
    (φ : Fin m → ℤ → F) (hconf : ∀ j i, i ∉ L.active → φ j i = 0) (x : X) (h r : ℕ → ℤ → F)
    (hrun : rt.RunsWith L W hostSat φ x h r) :
    hostSat x h ∧ rt.ProgAccepts L W φ (W.ports h) := by
  obtain ⟨hs, hsat, hp⟩ := hrun
  exact ⟨hs, r, rt.sat_of_cells L hwf hpl t0 ht0 ht0T φ hconf _ _ (merge_cells L h 0 r) hsat, hp⟩

/-- **Completeness:** whatever the program accepts on a host trace's ports, the runtime accepts
next to it. -/
theorem runtime_complete {X : Type*} {P : ℕ} (rt : Runtime F m) (L : Layout F) (W : Wiring P)
    (hostSat : X → (ℕ → ℤ → F) → Prop) (hwf : rt.wf = true) (hpl : rt.Placed L) (t0 : List F)
    (ht0 : rt.inputs.map Expr.cwhz = t0.map some) (ht0T : t0 ∈ rt.table)
    (φ : Fin m → ℤ → F) (hconf : ∀ j i, i ∉ L.active → φ j i = 0) (x : X) (h : ℕ → ℤ → F)
    (hacc : hostSat x h ∧ rt.ProgAccepts L W φ (W.ports h)) :
    ∃ r, rt.RunsWith L W hostSat φ x h r := by
  obtain ⟨hs, r, hsat, hp⟩ := hacc
  exact ⟨r, hs, rt.sat_of_cells L hwf hpl t0 ht0 ht0T φ hconf _ _ (merge_cells L 0 h r) hsat, hp⟩

end DeltaLean
