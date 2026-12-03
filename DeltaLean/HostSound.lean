import DeltaLean.Export.Checks

/-!
# The host's soundness, for every program

With conservativity enforced, the only way to make the fork's verifier accept a witness that
violates the host's constraints is a failure of the fork's knowledge soundness. So it happens on at
most a `halo2Error` fraction of the challenges, whatever program the prover chose.

The setting is that of `halo2Rel_of_extends`: a host `A` (stock Orchard) whose gates, lookups and
copy constraints are among those of the constraint system `B` that the fork proves (Orchard with
the runtime), and which reads none of `B`'s hidden columns, where the program lives.

* `KnowledgeSound.mono`: knowledge soundness is monotone in the relation.
* `halo2Rel_host`: conservativity for a host that reads no hidden column. A witness in `B`'s
  relation, with any hidden columns, is in `A`'s relation with every program.
* `host_violation`, `host_violation_subset`: **the only way.** If the fork's verifier for `B`
  accepts a prover whose advice violates `A`'s constraints, it has accepted round-1 polynomials
  that are not in `B`'s relation: the event that the fork's knowledge soundness bounds.
* `host_knowledgeSound`, `host_props_knowledgeSound`: so, for every bounded prover, whatever
  program it puts in the hidden columns, the challenges on which the verifier accepts a witness
  that violates `A`'s constraints are at most a `halo2Error B I` fraction; with property
  arguments, the error of `props_knowledgeSound_halo2`: properties don't help either.
* The stock key: `A`'s relation under the full key `I` is its relation under the stock host key
  `I.withFixed selA fixedA`, if the two keys have the same selector and fixed polynomials on every
  column `A` reads (`CS.KeyAgree`, `halo2Rel_withFixed`). `host_knowledgeSound_stock` and
  `host_props_knowledgeSound_stock` state the bound for `A`'s relation under its own key.
* `Export.Zuring.orchard_knowledgeSound` and the rest: the measured system's verifier accepts a
  witness that violates stock Orchard's constraints, for any program, on at most a
  `halo2Error cs I` fraction of the challenges.

**What an enforced conservativity check discharges.** The hypotheses about `A` and `B` are: `A`'s
gates and lookups are among `B`'s (`hg`, `hl`); `A` reads no hidden column (`hA`); both have the
same `lastRot` (`hlast`); the copy refinement (`e`, `hcol`, `hrow`, `hσ`: `e` maps `A`'s
permutation cells to `B`'s in the same column and row, and `B`'s copy permutation keeps each cycle
of `A`'s within one of its own); and, for the stock key, the selector and fixed agreement (`hkey`).
A conservativity check enforced at key generation would establish all of them. For the measured
system the first four, and `hcol` and `hrow` for `e = cellMap I`, are decided in
`Export/Checks.lean`; `hσ` and `hkey` remain, since the keys' permutations and fixed columns are
not exported. The other hypotheses are the fork's keygen checks (K1)–(K3) and halo2's `CS.WF` for
`B` (decided for the measured system), and halo2's requirements on the key (`Index.Degrees`,
`Index.Rows`, `Index.Copies`) and on the instance (degree below `n`).
-/

open Finset Polynomial

noncomputable section

namespace DeltaLean

variable {F : Type*} [Field F] {m : ℕ}

/-! ## Knowledge soundness is monotone in the relation -/

/-- **Knowledge soundness is monotone in the relation.** If every bounded prover in `rel` is in
`rel'`, a knowledge error for `rel` is one for `rel'`: the challenges on which `accept` holds but
`rel'` fails are among those on which `accept` holds but `rel` fails. -/
theorem KnowledgeSound.mono [Fintype F] {accept : Prover F m → Chal F → Prop}
    {rel rel' : Prover F m → Prop} {bounded : Prover F m → Prop} {ε : ℝ}
    (hrel : ∀ P, bounded P → rel P → rel' P) (h : KnowledgeSound accept rel bounded ε) :
    KnowledgeSound accept rel' bounded ε := by
  intro P hP
  refine le_trans (Nat.cast_le.2 (card_le_card ?_)) (h P hP)
  intro c hc
  simp only [mem_filter, mem_univ, true_and] at hc ⊢
  exact ⟨hc.1, fun hr => hc.2 (hrel P hP hr)⟩

/-! ## The only way: violating the host is a failure of the fork's knowledge soundness -/

/-- **Conservativity, for a host that reads no hidden column.** Let `A`'s gates and lookups be
among `B`'s (`hg`, `hl`), with the same `lastRot` (`hlast`); let `A` read no hidden column (`hA`);
and let `e` map `A`'s permutation cells to `B`'s cells in the same column and row (`hcol`,
`hrow`), with `B`'s copy permutation `σB` keeping each cycle of `A`'s `σA` within one of its own
(`hσ`). An enforced conservativity check would establish all of these. Then a witness in `B`'s
relation, with the hidden columns `hidden`, is in `A`'s relation with every program `φ`
(`halo2Rel_of_extends`, then `halo2Rel_hidden`). -/
theorem halo2Rel_host (A B : CS F m) (hg : ∀ g ∈ A.gates, g ∈ B.gates)
    (hl : ∀ l ∈ A.lookups, l ∈ B.lookups) (hlast : A.lastRot = B.lastRot)
    (hA : A.hiddenFree = true) (I : Index F) (inst : ℕ → F[X])
    (σA : Equiv.Perm (PermCell A (usableRows A I)))
    (σB : Equiv.Perm (PermCell B (usableRows B I)))
    (e : PermCell A (usableRows A I) → PermCell B (usableRows B I))
    (hcol : ∀ x, permCol B (e x).1 = permCol A x.1) (hrow : ∀ x, ((e x).2 : ℕ) = x.2)
    (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (e x) (e y)) (hidden : Fin m → F[X])
    (advice : ℕ → F[X]) (h : Halo2Rel B I inst σB hidden advice) (φ : Fin m → F[X]) :
    Halo2Rel A I inst σA φ advice :=
  (halo2Rel_hidden A hA I inst σA hidden φ advice).1
    (halo2Rel_of_extends A B hg hl hlast I inst σA σB e hcol hrow hσ hidden advice h)

/-- **The only way to break the host is to break the fork's knowledge soundness.** Under the
hypotheses of `halo2Rel_host`, which an enforced conservativity check would establish (`hg`, `hl`,
`hlast`, `hA`, and the copy refinement `e`, `hcol`, `hrow`, `hσ`): if the fork's verifier for `B`
accepts prover `P` on challenge `c`, and `P`'s advice violates `A`'s constraints with some program
`φ`, then the verifier accepted on `c` although `P`'s round-1 polynomials are not in `B`'s
relation. -/
theorem host_violation (A B : CS F m) (hg : ∀ g ∈ A.gates, g ∈ B.gates)
    (hl : ∀ l ∈ A.lookups, l ∈ B.lookups) (hlast : A.lastRot = B.lastRot)
    (hA : A.hiddenFree = true) (I : Index F) (inst : ℕ → F[X])
    (σA : Equiv.Perm (PermCell A (usableRows A I)))
    (σB : Equiv.Perm (PermCell B (usableRows B I)))
    (e : PermCell A (usableRows A I) → PermCell B (usableRows B I))
    (hcol : ∀ x, permCol B (e x).1 = permCol A x.1) (hrow : ∀ x, ((e x).2 : ℕ) = x.2)
    (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (e x) (e y)) (P : Prover F m) (c : Chal F)
    (φ : Fin m → F[X]) (hacc : acceptFork B I inst P c)
    (hφ : ¬ Halo2Rel A I inst σA φ P.advice) :
    acceptFork B I inst P c ∧ ¬ Halo2Rel B I inst σB P.hidden P.advice :=
  ⟨hacc, fun hB =>
    hφ (halo2Rel_host A B hg hl hlast hA I inst σA σB e hcol hrow hσ P.hidden P.advice hB φ)⟩

open Classical in
/-- **The event inclusion.** Under the hypotheses of `halo2Rel_host`, which an enforced
conservativity check would establish (`hg`, `hl`, `hlast`, `hA`, and the copy refinement `e`,
`hcol`, `hrow`, `hσ`): for every prover, the challenges on which the fork's verifier for `B`
accepts although the advice violates `A`'s constraints with some program are among those on which
it accepts although the round-1 polynomials are not in `B`'s relation, the event that the fork's
knowledge soundness bounds (`fork_knowledgeSound_halo2`). -/
theorem host_violation_subset [Fintype F] (A B : CS F m) (hg : ∀ g ∈ A.gates, g ∈ B.gates)
    (hl : ∀ l ∈ A.lookups, l ∈ B.lookups) (hlast : A.lastRot = B.lastRot)
    (hA : A.hiddenFree = true) (I : Index F) (inst : ℕ → F[X])
    (σA : Equiv.Perm (PermCell A (usableRows A I)))
    (σB : Equiv.Perm (PermCell B (usableRows B I)))
    (e : PermCell A (usableRows A I) → PermCell B (usableRows B I))
    (hcol : ∀ x, permCol B (e x).1 = permCol A x.1) (hrow : ∀ x, ((e x).2 : ℕ) = x.2)
    (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (e x) (e y)) (P : Prover F m) :
    (univ.filter fun c : Chal F =>
        acceptFork B I inst P c ∧ ¬ ∀ φ, Halo2Rel A I inst σA φ P.advice) ⊆
      univ.filter fun c : Chal F =>
        acceptFork B I inst P c ∧ ¬ Halo2Rel B I inst σB P.hidden P.advice := by
  intro c hc
  simp only [mem_filter, mem_univ, true_and] at hc ⊢
  exact ⟨hc.1, fun hB => hc.2 fun φ =>
    halo2Rel_host A B hg hl hlast hA I inst σA σB e hcol hrow hσ P.hidden P.advice hB φ⟩

/-! ## The host's constraints hold, for every program -/

/-- **The host's constraints hold, for every program.** Let `B` pass (K1)–(K3) and `CS.WF`, let
the key `I` and the instance meet halo2's requirements for `B` and its copy permutation `σB`
(`hD`, `hR`, `hC`, `hinst`), and let `A` and `B` satisfy the hypotheses of `halo2Rel_host`, which
an enforced conservativity check would establish (`hg`, `hl`, `hlast`, `hA`, and the copy
refinement `e`, `hcol`, `hrow`, `hσ`). Then the fork's verifier for `B` is knowledge-sound, with
`B`'s error `halo2Error B I`, for the relation "the advice satisfies `A`'s constraints, with every
program in the hidden columns": for every bounded prover, whatever program it chose, the
challenges on which the verifier accepts although the advice violates `A`'s constraints are at
most a `halo2Error B I` fraction. -/
theorem host_knowledgeSound [Fintype F] (A B : CS F m) (hg : ∀ g ∈ A.gates, g ∈ B.gates)
    (hl : ∀ l ∈ A.lookups, l ∈ B.lookups) (hlast : A.lastRot = B.lastRot)
    (hA : A.hiddenFree = true) (h1 : K1 B) (h2 : K2 B) (h3 : K3 B) (hcs : B.WF) (I : Index F)
    (inst : ℕ → F[X]) (σA : Equiv.Perm (PermCell A (usableRows A I)))
    (σB : Equiv.Perm (PermCell B (usableRows B I)))
    (e : PermCell A (usableRows A I) → PermCell B (usableRows B I))
    (hcol : ∀ x, permCol B (e x).1 = permCol A x.1) (hrow : ∀ x, ((e x).2 : ℕ) = x.2)
    (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (e x) (e y)) (hD : I.Degrees)
    (hR : I.Rows (usableRows B I)) (hC : I.Copies B (usableRows B I) σB)
    (hinst : ∀ c, (inst c).natDegree < I.n) :
    KnowledgeSound (acceptFork B I inst) (fun P => ∀ φ, Halo2Rel A I inst σA φ P.advice)
      (fun P => P.Bounded I.n I.d) (halo2Error B I) := by
  refine KnowledgeSound.mono ?_
    (fork_knowledgeSound_halo2 B h1 h2 h3 hcs I inst σB hD hR hC hinst)
  intro P _ hB φ
  exact halo2Rel_host A B hg hl hlast hA I inst σA σB e hcol hrow hσ P.hidden P.advice hB φ

open Classical in
/-- **With property arguments, properties don't help either.** Under the hypotheses of
`host_knowledgeSound` (among them those an enforced conservativity check would establish: `hg`,
`hl`, `hlast`, `hA`, and the copy refinement `e`, `hcol`, `hrow`, `hσ`), for a package prover
with `K` properties whose polynomials `P_k = L_k - Z_S Q_k` have degree at most `D`, the
challenges on which the fork accepts although the advice violates `A`'s constraints with some
program, or some property fails, number at most
`halo2Error B I · |challenges| + (K + K D) |F × Chal F|`, the bound of
`props_knowledgeSound_halo2`. -/
theorem host_props_knowledgeSound [Fintype F] [DecidableEq F] (A B : CS F m)
    (hg : ∀ g ∈ A.gates, g ∈ B.gates) (hl : ∀ l ∈ A.lookups, l ∈ B.lookups)
    (hlast : A.lastRot = B.lastRot) (hA : A.hiddenFree = true) (h1 : K1 B) (h2 : K2 B)
    (h3 : K3 B) (hcs : B.WF) (I : Index F) (inst : ℕ → F[X])
    (σA : Equiv.Perm (PermCell A (usableRows A I)))
    (σB : Equiv.Perm (PermCell B (usableRows B I)))
    (e : PermCell A (usableRows A I) → PermCell B (usableRows B I))
    (hcol : ∀ x, permCol B (e x).1 = permCol A x.1) (hrow : ∀ x, ((e x).2 : ℕ) = x.2)
    (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (e x) (e y)) (hDeg : I.Degrees)
    (hR : I.Rows (usableRows B I)) (hC : I.Copies B (usableRows B I) σB)
    (hinst : ∀ c, (inst c).natDegree < I.n) (K D : ℕ) (props : ℕ → Property F m)
    (P : PProver F m) (hP : ∀ βp, (P.toProver βp).Bounded I.n I.d)
    (hD : ∀ βp, ∀ k < K, ((props k).poly I.omega P.hidden βp (P.quot βp k)).natDegree ≤ D) :
    ((univ.filter fun ω : PChal F => acceptProps B I inst K props P ω ∧
        ¬ ((∀ φ, Halo2Rel A I inst σA φ (P.rest ω.1.1).advice) ∧
          ∀ k < K, (props k).Holds I.omega P.hidden ω.1.1)).card : ℝ) ≤
      halo2Error B I * Fintype.card (PChal F) + (K + K * D) * Fintype.card (F × Chal F) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_))
    (props_knowledgeSound_halo2 B h1 h2 h3 hcs I inst σB hDeg hR hC hinst K D props P hP hD)
  intro ω hω
  simp only [mem_filter, mem_univ, true_and] at hω ⊢
  exact ⟨hω.1, fun hB => hω.2 ⟨fun φ =>
    halo2Rel_host A B hg hl hlast hA I inst σA σB e hcol hrow hσ P.hidden _ hB.1 φ, hB.2⟩⟩

/-! ## The stock key

The relation above is `A`'s under the full key `I`, whose selector and fixed polynomials are
`B`'s. The stock host key, made for `A` alone on the same domain, has `A`'s own. `A`'s relation
reads, of a key, the domain and the selector and fixed polynomials (and the verifier-computed
polynomials, which no gate or lookup of a halo2 circuit reads); its copy permutation is an
argument. So the stock key is `I.withFixed selA fixedA`, and if it agrees with `I` on every
selector and fixed column `A` reads, `A`'s relation is the same under both keys. -/

/-- The key `I` with the selector polynomials `sel` and the fixed polynomials `fx` in place of its
own: the same domain, quotient degree bound and verifier-computed polynomials. -/
def Index.withFixed (I : Index F) (sel fx : ℕ → F[X]) : Index F :=
  { I with selector := sel, fixed := fx }

namespace Expr

/-- The keys `I` and `I'` have the same polynomial for every selector and every fixed column (at
any rotation) that `e` reads. -/
def KeyAgree (I I' : Index F) : Expr F m → Prop
  | .const _ => True
  | .selector s => I.selector s = I'.selector s
  | .fixed c _ => I.fixed c = I'.fixed c
  | .advice _ _ => True
  | .inst _ _ => True
  | .hidden _ _ => True
  | .known _ => True
  | .permuted _ _ => True
  | .product _ _ => True
  | .neg a => a.KeyAgree I I'
  | .add a b => a.KeyAgree I I' ∧ b.KeyAgree I I'
  | .mul a b => a.KeyAgree I I' ∧ b.KeyAgree I I'
  | .scale a _ => a.KeyAgree I I'

/-- **The congruence.** If the keys `I.withFixed sel fx` and `I` have the same polynomial for every
selector and fixed column `e` reads, `e` has the same value under both, on every row. -/
theorem eval_withFixed (I : Index F) (sel fx : ℕ → F[X]) (inst : ℕ → F[X])
    (hidden : Fin m → F[X]) (advice : ℕ → F[X]) (j : ℕ) :
    ∀ e : Expr F m, e.KeyAgree (I.withFixed sel fx) I →
      e.eval (rowEnv (I.withFixed sel fx) inst hidden advice j) =
        e.eval (rowEnv I inst hidden advice j) := by
  intro e
  induction e with
  | selector s =>
    intro h
    have h' : sel s = I.selector s := h
    exact congrArg (Polynomial.eval (I.omega ^ j)) h'
  | fixed c r =>
    intro h
    have h' : fx c = I.fixed c := h
    exact congrArg (Polynomial.eval (I.omega ^ j * I.omega ^ r)) h'
  | neg a ih =>
    intro h
    simp only [KeyAgree] at h
    simp only [eval, ih h]
  | add a b iha ihb =>
    intro h
    simp only [KeyAgree] at h
    simp only [eval, iha h.1, ihb h.2]
  | mul a b iha ihb =>
    intro h
    simp only [KeyAgree] at h
    simp only [eval, iha h.1, ihb h.2]
  | scale a c ih =>
    intro h
    simp only [KeyAgree] at h
    simp only [eval, ih h]
  | _ => intro _; rfl

end Expr

/-- **The selector and fixed agreement on what `A` reads.** The keys `I` and `I'` have the same
polynomial for every selector and every fixed column that `A`'s relation reads: in its gates, in
its lookups' input and table expressions, and among its permutation columns (the query of
permutation column `c` reads fixed column `q` exactly when `c = .fixed q`). An enforced
conservativity check would establish it for the full key and the stock host key. -/
def CS.KeyAgree (A : CS F m) (I I' : Index F) : Prop :=
  (∀ g ∈ A.gates, g.KeyAgree I I') ∧
    (∀ l ∈ A.lookups, (∀ e ∈ l.inputs, e.KeyAgree I I') ∧ ∀ e ∈ l.table, e.KeyAgree I I') ∧
      ∀ s ∈ A.perm, ∀ c ∈ s, (Col.query c : Expr F m).KeyAgree I I'

/-- **`A`'s relation under the stock key is its relation under the full key.** If the keys
`I.withFixed sel fx` and `I` agree on every selector and fixed column `A` reads (`hkey`, which an
enforced conservativity check would establish), `A`'s relation is the same under both, for every
copy permutation, hidden columns and advice. -/
theorem halo2Rel_withFixed (A : CS F m) (I : Index F) (sel fx : ℕ → F[X])
    (hkey : A.KeyAgree (I.withFixed sel fx) I) (inst : ℕ → F[X])
    (σ : Equiv.Perm (PermCell A (usableRows A I))) (hidden : Fin m → F[X])
    (advice : ℕ → F[X]) :
    Halo2Rel A (I.withFixed sel fx) inst σ hidden advice ↔ Halo2Rel A I inst σ hidden advice := by
  obtain ⟨hg, hl, hp⟩ := hkey
  have hev : ∀ e : Expr F m, e.KeyAgree (I.withFixed sel fx) I → ∀ j,
      e.eval (rowEnv (I.withFixed sel fx) inst hidden advice j) =
        e.eval (rowEnv I inst hidden advice j) :=
    fun e he j => Expr.eval_withFixed I sel fx inst hidden advice j e he
  have hgates : GatesHold A (I.withFixed sel fx) inst hidden advice ↔
      GatesHold A I inst hidden advice := by
    constructor
    · intro h g hgm j hj
      rw [← hev g (hg g hgm) j]
      exact h g hgm j hj
    · intro h g hgm j hj
      rw [hev g (hg g hgm) j]
      exact h g hgm j hj
  have htup : ∀ l ∈ A.lookups, ∀ j,
      rowTuple (I.withFixed sel fx) inst hidden advice l.inputs j =
          rowTuple I inst hidden advice l.inputs j ∧
        rowTuple (I.withFixed sel fx) inst hidden advice l.table j =
          rowTuple I inst hidden advice l.table j :=
    fun l hlm j => ⟨List.map_congr_left fun e he => hev e ((hl l hlm).1 e he) j,
      List.map_congr_left fun e he => hev e ((hl l hlm).2 e he) j⟩
  have hlook : LookupsHold A (I.withFixed sel fx) inst (usableRows A (I.withFixed sel fx))
        hidden advice ↔ LookupsHold A I inst (usableRows A I) hidden advice := by
    constructor
    · intro h l hlm i hi
      obtain ⟨i', hi', he⟩ := h l hlm i hi
      exact ⟨i', hi', by rw [← (htup l hlm i).1, ← (htup l hlm i').2]; exact he⟩
    · intro h l hlm i hi
      obtain ⟨i', hi', he⟩ := h l hlm i hi
      exact ⟨i', hi', by rw [(htup l hlm i).1, (htup l hlm i').2]; exact he⟩
  have hq : ∀ c, (Col.query (permCol A c) : Expr F m).KeyAgree (I.withFixed sel fx) I := by
    intro c
    rcases getD_mem_or (Col.advice 0) A.perm.flatten c with h | h
    · obtain ⟨s, hs, hc⟩ := List.mem_flatten.1 h
      exact hp s hs _ hc
    · simp only [permCol, h, Col.query, Expr.KeyAgree]
  have hpv : ∀ c j, permVal A (I.withFixed sel fx) inst hidden advice c j =
      permVal A I inst hidden advice c j := fun c j => hev _ (hq c) j
  have hcopy : CopiesHold A (I.withFixed sel fx) inst (usableRows A (I.withFixed sel fx)) σ
        hidden advice ↔ CopiesHold A I inst (usableRows A I) σ hidden advice := by
    constructor
    · intro h x y hxy
      rw [← hpv x.1 x.2, ← hpv y.1 y.2]
      exact h x y hxy
    · intro h x y hxy
      rw [hpv x.1 x.2, hpv y.1 y.2]
      exact h x y hxy
  exact and_congr hgates (and_congr hcopy hlook)

/-- **The host's own relation under its own key holds, for every program.** `host_knowledgeSound`
with `A`'s relation under the stock host key `I.withFixed selA fixedA`: given that it has the full
key's selector and fixed polynomials on every column `A` reads (`hkey`), for every bounded prover,
whatever program it chose, the challenges on which the fork's verifier for `B` accepts although
the advice violates `A`'s constraints under `A`'s own key are at most a `halo2Error B I` fraction.
An enforced conservativity check would establish `hg`, `hl`, `hlast`, `hA`, the copy refinement
`e`, `hcol`, `hrow`, `hσ`, and `hkey`. -/
theorem host_knowledgeSound_stock [Fintype F] (A B : CS F m) (hg : ∀ g ∈ A.gates, g ∈ B.gates)
    (hl : ∀ l ∈ A.lookups, l ∈ B.lookups) (hlast : A.lastRot = B.lastRot)
    (hA : A.hiddenFree = true) (h1 : K1 B) (h2 : K2 B) (h3 : K3 B) (hcs : B.WF) (I : Index F)
    (inst : ℕ → F[X]) (σA : Equiv.Perm (PermCell A (usableRows A I)))
    (σB : Equiv.Perm (PermCell B (usableRows B I)))
    (e : PermCell A (usableRows A I) → PermCell B (usableRows B I))
    (hcol : ∀ x, permCol B (e x).1 = permCol A x.1) (hrow : ∀ x, ((e x).2 : ℕ) = x.2)
    (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (e x) (e y)) (hD : I.Degrees)
    (hR : I.Rows (usableRows B I)) (hC : I.Copies B (usableRows B I) σB)
    (hinst : ∀ c, (inst c).natDegree < I.n) (selA fixedA : ℕ → F[X])
    (hkey : A.KeyAgree (I.withFixed selA fixedA) I) :
    KnowledgeSound (acceptFork B I inst)
      (fun P => ∀ φ, Halo2Rel A (I.withFixed selA fixedA) inst σA φ P.advice)
      (fun P => P.Bounded I.n I.d) (halo2Error B I) := by
  refine KnowledgeSound.mono ?_
    (host_knowledgeSound A B hg hl hlast hA h1 h2 h3 hcs I inst σA σB e hcol hrow hσ hD hR hC
      hinst)
  intro P _ hP φ
  exact (halo2Rel_withFixed A I selA fixedA hkey inst σA φ P.advice).2 (hP φ)

open Classical in
/-- **With property arguments, under the host's own key.** `host_props_knowledgeSound` with `A`'s
relation under the stock host key `I.withFixed selA fixedA`, given the selector and fixed
agreement `hkey`. An enforced conservativity check would establish `hg`, `hl`, `hlast`, `hA`, the
copy refinement `e`, `hcol`, `hrow`, `hσ`, and `hkey`. -/
theorem host_props_knowledgeSound_stock [Fintype F] [DecidableEq F] (A B : CS F m)
    (hg : ∀ g ∈ A.gates, g ∈ B.gates) (hl : ∀ l ∈ A.lookups, l ∈ B.lookups)
    (hlast : A.lastRot = B.lastRot) (hA : A.hiddenFree = true) (h1 : K1 B) (h2 : K2 B)
    (h3 : K3 B) (hcs : B.WF) (I : Index F) (inst : ℕ → F[X])
    (σA : Equiv.Perm (PermCell A (usableRows A I)))
    (σB : Equiv.Perm (PermCell B (usableRows B I)))
    (e : PermCell A (usableRows A I) → PermCell B (usableRows B I))
    (hcol : ∀ x, permCol B (e x).1 = permCol A x.1) (hrow : ∀ x, ((e x).2 : ℕ) = x.2)
    (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (e x) (e y)) (hDeg : I.Degrees)
    (hR : I.Rows (usableRows B I)) (hC : I.Copies B (usableRows B I) σB)
    (hinst : ∀ c, (inst c).natDegree < I.n) (selA fixedA : ℕ → F[X])
    (hkey : A.KeyAgree (I.withFixed selA fixedA) I) (K D : ℕ) (props : ℕ → Property F m)
    (P : PProver F m) (hP : ∀ βp, (P.toProver βp).Bounded I.n I.d)
    (hD : ∀ βp, ∀ k < K, ((props k).poly I.omega P.hidden βp (P.quot βp k)).natDegree ≤ D) :
    ((univ.filter fun ω : PChal F => acceptProps B I inst K props P ω ∧
        ¬ ((∀ φ, Halo2Rel A (I.withFixed selA fixedA) inst σA φ (P.rest ω.1.1).advice) ∧
          ∀ k < K, (props k).Holds I.omega P.hidden ω.1.1)).card : ℝ) ≤
      halo2Error B I * Fintype.card (PChal F) + (K + K * D) * Fintype.card (F × Chal F) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_))
    (host_props_knowledgeSound A B hg hl hlast hA h1 h2 h3 hcs I inst σA σB e hcol hrow hσ hDeg
      hR hC hinst K D props P hP hD)
  intro ω hω
  simp only [mem_filter, mem_univ, true_and] at hω ⊢
  exact ⟨hω.1, fun hB => hω.2 ⟨fun φ =>
    (halo2Rel_withFixed A I selA fixedA hkey inst σA φ _).2 (hB.1 φ), hB.2⟩⟩

end DeltaLean

/-! ## The measured system: Orchard inside Zuring -/

namespace DeltaLean.Export.Zuring

open Zcash.Arithmetic (Fp)

/-- **The only way to break Orchard is to break the fork's knowledge soundness**, for the measured
system: if its verifier accepts prover `P` on challenge `c`, and `P`'s advice violates stock
Orchard's constraints with some program `φ`, then the verifier accepted on `c` although `P`'s
round-1 polynomials are not in the measured system's relation. Of the hypotheses an enforced
conservativity check would establish, only the copy refinement `hσ` is left; the others are
decided (`orchard_gates_mem`, `orchard_lookups_mem`, `orchard_lastRot`, `orchard_hiddenFree`,
`cellMap_col`). -/
theorem orchard_violation (I : Index Fp) (inst : ℕ → Fp[X])
    (σA : Equiv.Perm (PermCell orchard (usableRows orchard I)))
    (σB : Equiv.Perm (PermCell cs (usableRows cs I)))
    (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (cellMap I x) (cellMap I y))
    (P : Prover Fp 24) (c : Chal Fp) (φ : Fin 24 → Fp[X]) (hacc : acceptFork cs I inst P c)
    (hφ : ¬ Halo2Rel orchard I inst σA φ P.advice) :
    acceptFork cs I inst P c ∧ ¬ Halo2Rel cs I inst σB P.hidden P.advice :=
  ⟨hacc, fun h => hφ (conservative I inst σA σB hσ P.hidden P.advice h φ)⟩

open Classical in
/-- **The event inclusion for the measured system.** For every prover, the challenges on which
the measured system's verifier accepts although the advice violates stock Orchard's constraints
with some program are among those on which it accepts although the round-1 polynomials are not
in the measured system's relation. The one hypothesis left of those an enforced conservativity
check would establish is the copy refinement `hσ`. -/
theorem orchard_violation_subset (I : Index Fp) (inst : ℕ → Fp[X])
    (σA : Equiv.Perm (PermCell orchard (usableRows orchard I)))
    (σB : Equiv.Perm (PermCell cs (usableRows cs I)))
    (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (cellMap I x) (cellMap I y))
    (P : Prover Fp 24) :
    (univ.filter fun c : Chal Fp =>
        acceptFork cs I inst P c ∧ ¬ ∀ φ, Halo2Rel orchard I inst σA φ P.advice) ⊆
      univ.filter fun c : Chal Fp =>
        acceptFork cs I inst P c ∧ ¬ Halo2Rel cs I inst σB P.hidden P.advice := by
  -- No binder of type `c ∈ univ.filter _`: a linter would unfold `univ` over `Fp`.
  intro c
  simp only [mem_filter, mem_univ, true_and]
  intro hc
  exact ⟨hc.1, fun h => hc.2 fun φ => conservative I inst σA σB hσ P.hidden P.advice h φ⟩

/-- **Orchard's constraints hold in the measured system, for every program.** The fork's verifier
for the measured key accepts a witness that violates stock Orchard's constraints, whatever program
the prover chose, on at most a `halo2Error cs I` fraction of the challenges: `fork_knowledgeSound`
and `conservative`. The hypotheses left are the copy refinement `hσ`, which an enforced
conservativity check would establish (the inclusion of Orchard's gates and lookups, its reading no
hidden column and the same `lastRot` are decided), and halo2's requirements on the key and the
instance (`hD`, `hR`, `hC`, `hinst`). -/
theorem orchard_knowledgeSound (I : Index Fp) (inst : ℕ → Fp[X])
    (σA : Equiv.Perm (PermCell orchard (usableRows orchard I)))
    (σB : Equiv.Perm (PermCell cs (usableRows cs I)))
    (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (cellMap I x) (cellMap I y))
    (hD : I.Degrees) (hR : I.Rows (usableRows cs I)) (hC : I.Copies cs (usableRows cs I) σB)
    (hinst : ∀ c, (inst c).natDegree < I.n) :
    KnowledgeSound (acceptFork cs I inst) (fun P => ∀ φ, Halo2Rel orchard I inst σA φ P.advice)
      (fun P => P.Bounded I.n I.d) (halo2Error cs I) := by
  refine KnowledgeSound.mono ?_ (fork_knowledgeSound I inst σB hD hR hC hinst)
  intro P _ hB φ
  exact conservative I inst σA σB hσ P.hidden P.advice hB φ

open Classical in
/-- **Orchard's constraints hold in the measured system, with property arguments**:
`props_knowledgeSound` and `conservative`. With `K` properties whose polynomials have degree at
most `D`, the challenges on which the fork accepts although the advice violates stock Orchard's
constraints with some program, or some property fails, number at most
`halo2Error cs I · |challenges| + (K + K D) |Fp × Chal Fp|`. The hypotheses left are the copy
refinement `hσ`, which an enforced conservativity check would establish, and halo2's requirements
on the key and the instance. -/
theorem orchard_props_knowledgeSound (I : Index Fp) (inst : ℕ → Fp[X])
    (σA : Equiv.Perm (PermCell orchard (usableRows orchard I)))
    (σB : Equiv.Perm (PermCell cs (usableRows cs I)))
    (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (cellMap I x) (cellMap I y))
    (hDeg : I.Degrees) (hR : I.Rows (usableRows cs I)) (hC : I.Copies cs (usableRows cs I) σB)
    (hinst : ∀ c, (inst c).natDegree < I.n) (K D : ℕ) (props : ℕ → Property Fp 24)
    (P : PProver Fp 24) (hP : ∀ βp, (P.toProver βp).Bounded I.n I.d)
    (hD : ∀ βp, ∀ k < K, ((props k).poly I.omega P.hidden βp (P.quot βp k)).natDegree ≤ D) :
    ((univ.filter fun ω : PChal Fp => acceptProps cs I inst K props P ω ∧
        ¬ ((∀ φ, Halo2Rel orchard I inst σA φ (P.rest ω.1.1).advice) ∧
          ∀ k < K, (props k).Holds I.omega P.hidden ω.1.1)).card : ℝ) ≤
      halo2Error cs I * Fintype.card (PChal Fp) + (K + K * D) * Fintype.card (Fp × Chal Fp) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_))
    (props_knowledgeSound I inst σB hDeg hR hC hinst K D props P hP hD)
  intro ω
  simp only [mem_filter, mem_univ, true_and]
  intro hω
  exact ⟨hω.1, fun h => hω.2 ⟨fun φ =>
    conservative I inst σA σB hσ P.hidden _ h.1 φ, h.2⟩⟩

/-- **Orchard's own relation under stock Orchard's key holds, for every program.**
`orchard_knowledgeSound` with Orchard's relation under the stock key `I.withFixed selA fixedA`
(stock Orchard's selector and fixed polynomials, on the measured key's domain), given that they
are the measured key's on every column Orchard reads (`hkey`). The hypotheses an enforced
conservativity check would establish are the copy refinement `hσ` and `hkey`; the rest are
halo2's requirements on the key and the instance. -/
theorem orchard_knowledgeSound_stock (I : Index Fp) (inst : ℕ → Fp[X])
    (σA : Equiv.Perm (PermCell orchard (usableRows orchard I)))
    (σB : Equiv.Perm (PermCell cs (usableRows cs I)))
    (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (cellMap I x) (cellMap I y))
    (hD : I.Degrees) (hR : I.Rows (usableRows cs I)) (hC : I.Copies cs (usableRows cs I) σB)
    (hinst : ∀ c, (inst c).natDegree < I.n) (selA fixedA : ℕ → Fp[X])
    (hkey : orchard.KeyAgree (I.withFixed selA fixedA) I) :
    KnowledgeSound (acceptFork cs I inst)
      (fun P => ∀ φ, Halo2Rel orchard (I.withFixed selA fixedA) inst σA φ P.advice)
      (fun P => P.Bounded I.n I.d) (halo2Error cs I) := by
  refine KnowledgeSound.mono ?_ (orchard_knowledgeSound I inst σA σB hσ hD hR hC hinst)
  intro P _ hP φ
  exact (halo2Rel_withFixed orchard I selA fixedA hkey inst σA φ P.advice).2 (hP φ)

open Classical in
/-- **With property arguments, under stock Orchard's key.** `orchard_props_knowledgeSound` with
Orchard's relation under the stock key `I.withFixed selA fixedA`, given the selector and fixed
agreement `hkey`. The hypotheses an enforced conservativity check would establish are the copy
refinement `hσ` and `hkey`. -/
theorem orchard_props_knowledgeSound_stock (I : Index Fp) (inst : ℕ → Fp[X])
    (σA : Equiv.Perm (PermCell orchard (usableRows orchard I)))
    (σB : Equiv.Perm (PermCell cs (usableRows cs I)))
    (hσ : ∀ x y, σA.SameCycle x y → σB.SameCycle (cellMap I x) (cellMap I y))
    (hDeg : I.Degrees) (hR : I.Rows (usableRows cs I)) (hC : I.Copies cs (usableRows cs I) σB)
    (hinst : ∀ c, (inst c).natDegree < I.n) (selA fixedA : ℕ → Fp[X])
    (hkey : orchard.KeyAgree (I.withFixed selA fixedA) I) (K D : ℕ)
    (props : ℕ → Property Fp 24) (P : PProver Fp 24)
    (hP : ∀ βp, (P.toProver βp).Bounded I.n I.d)
    (hD : ∀ βp, ∀ k < K, ((props k).poly I.omega P.hidden βp (P.quot βp k)).natDegree ≤ D) :
    ((univ.filter fun ω : PChal Fp => acceptProps cs I inst K props P ω ∧
        ¬ ((∀ φ, Halo2Rel orchard (I.withFixed selA fixedA) inst σA φ (P.rest ω.1.1).advice) ∧
          ∀ k < K, (props k).Holds I.omega P.hidden ω.1.1)).card : ℝ) ≤
      halo2Error cs I * Fintype.card (PChal Fp) + (K + K * D) * Fintype.card (Fp × Chal Fp) := by
  refine le_trans (Nat.cast_le.2 (card_le_card ?_))
    (orchard_props_knowledgeSound I inst σA σB hσ hDeg hR hC hinst K D props P hP hD)
  intro ω
  simp only [mem_filter, mem_univ, true_and]
  intro hω
  exact ⟨hω.1, fun h => hω.2 ⟨fun φ =>
    (halo2Rel_withFixed orchard I selA fixedA hkey inst σA φ _).2 (h.1 φ), h.2⟩⟩

end DeltaLean.Export.Zuring
