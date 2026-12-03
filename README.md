# delta-lean: soundness and program hiding of delta execution arguments, and halo2's soundness

This is the Lean development of the paper *Delta Execution Arguments: Private Programs on Public
Circuits*, by Abhinav Vishnu (Strahn Cryptography), described in its appendix on machine-checked
proofs; [What is proved](#what-is-proved) maps the paper's statements to the Lean results. The
development was written by Claude Opus 5.5 (Anthropic) and cross-checked by the author. To check
it, run `./check.sh` (see [Building](#building)).

A Lean 4 / Mathlib development that machine-checks the soundness of what the paper adds to
halo2, at the level of polynomial IOPs, and the non-interference corollary at the level of the
runtime's constraint system. halo2's own PIOP soundness, which the paper relies on, is proved
too (`DeltaLean/Halo2/`), so the fork's PIOP is knowledge-sound with no assumption about halo2,
given well-formedness conditions on the verifying key and the constraint system. The
zero-knowledge side, program hiding, is proved at the level of the PIOP plus the multiopen
argument (`DeltaLean/ZK/`): the verifier's view of a proof has the same distribution whatever
the program and the witness, with an explicit simulator. The model's hypotheses about the real
circuits are checked on their constraint systems, exported from the Rust code
(`DeltaLean/Export/`, see [The exported constraint systems](#the-exported-constraint-systems)):
(K1)–(K3), halo2's well-formedness, conservativity over stock Orchard, the runtime's structure
and layout, and halo2's blinding rule, by kernel computation. The paper's runtime is sound and
complete next to any host (see [The runtime next to a host](#the-runtime-next-to-a-host)), and it
is tied to halo2's relation for the measured system. Everything
builds with no `sorry`, and every main result depends only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), checked by `Audit.lean`.

## What is proved

| Paper | Lean (`DeltaLean/…`) | Statement |
|---|---|---|
| Lemma (Linearization) | `linearization`, `Expr.evalForm_correct`, `Expr.evalForm_withHidden`, `foldForms_correct` (`Linearization.lean`) | For constraints of hidden degree ≤ 1 that query hidden columns only at rotation 0, the verifier's folded form `K + ∑_j c_j f_j(x)` is linear, is computed without any evaluation of a hidden column, and equals halo2's folded value `∑_i y^i g_i(x)` for every assignment of the hidden columns. |
| (K1)–(K3) and the sentence after them | `constraints_linear` (`Halo2.lean`) | Under the fork's three keygen checks, *every* constraint halo2's verifier folds is linear in the hidden columns: the gates, the permutation argument's constraints and each lookup's five constraints (built here exactly as halo2's verifier builds them). |
| "Soundness is preserved" (the (P1) argument for the homomorphic instantiation) | `acceptFork_iff`, `acceptFork_eq`, `fork_knowledgeSound` (`Relative.lean`) | For every constraint system passing (K1)–(K3), every prover and every challenge, the fork's verifier (reject a nonlinear fold, then `r(x) = 0`) accepts exactly when halo2's verifier accepts with the hidden columns as first-round advice. Hence if that halo2 PIOP is knowledge-sound with error ε, the fork's PIOP is too, with the same ε. |
| halo2's PIOP is knowledge-sound (what the (P1) argument takes from halo2) | `halo2_knowledgeSound` (`Halo2/Soundness.lean`) | For a constraint system with `CS.WF` and a verifying key with `Index.Degrees`, `Index.Rows` and `Index.Copies` (see below), halo2's verifier with the hidden columns as first-round advice is knowledge-sound for `Halo2Rel` with error `halo2Error`, against every prover within the commitments' degree bounds. `Halo2Rel` says that, for the round-1 polynomials, every gate vanishes on the whole domain, cells in the same cycle of the copy permutation `σ` hold equal values on the usable rows, and every lookup input tuple on a usable row is a table tuple on a usable row. |
| … its vanishing argument | `acceptH2_iff`, `card_accept_not_vanish`, `vanishing_sound`, `gates_sound` (`Halo2/Vanishing.lean`) | Except for a `(N − 1 + D_E)/|F|` fraction of challenges, acceptance means every constraint the verifier folds vanishes on `ω^0, …, ω^{n−1}`: Schwartz–Zippel in `x` for `E = ∑_i y^i g_i − (X^n − 1) h`, of degree at most `D_E`, and in `y` at a failing row fixed before `y` is drawn. |
| … its lookup argument | `lookup_rows`, `lookup_chain`, `card_vanish_not_lookups`, `lookups_sound`, `lookups_knowledge` (`Halo2/Lookup.lean`) | If the constraints vanish, every lookup input tuple on a usable row is a table tuple on a usable row, except for a `(u(K − 1) + 4u)/|F|` fraction. The running product telescopes, good `β` and `γ` turn the product identity into two multiset identities, the run structure carries every input to the table, and a good `θ` decompresses. |
| … its permutation argument | `perm_rows`, `perm_product`, `card_pair_map_eq_le`, `perm_chain`, `card_vanish_not_copies`, `copies_sound`, `copies_knowledge` (`Halo2/Permutation.lean`) | If the constraints vanish, cells in the same cycle of `σ` hold equal values, except for a `3Wu/|F|` fraction (`W` permutation columns). The grand products telescope across rows and sets, Schwartz–Zippel for pairs (`card_pair_map_eq_le`, over any field) gives the multiset of `(value, name)` pairs, and distinct names give the copy constraints. |
| "Soundness is preserved", with no assumption about halo2 | `fork_knowledgeSound_halo2`, `props_knowledgeSound_halo2` (`Halo2/Soundness.lean`) | `fork_knowledgeSound` and `props_knowledgeSound` composed with `halo2_knowledgeSound`: the fork's PIOP, without or with properties, is knowledge-sound for `Halo2Rel` with error `halo2Error` (plus `(K + K·D)/|F|` with `K` properties). |
| Theorem (Property arguments) | `props_knowledgeSound`, `props_knowledgeSound_prob`, `random_combination` (`Properties.lean`) | With `K` properties whose polynomials `P_k = L_k − Z_S Q_k` have degree ≤ `D`, the fork accepts while the relation or some property fails with probability at most `ε + (K + K·D)/|F|`. For `Random` coefficients `λ_j = β^j`, a column that doesn't vanish on `S` slips through for at most `m − 1` values of `β`. |
| Theorem (Set gate), soundness; (G1) for the Schnorr gate | `gateD_com`, `setGate_sound`, `setGate_bad_card`, `setGate_soundness` (`SetGate.lean`) | Outside at most `N(m − 1)` values of `α` (the paper's `Nm/|F|`), an accepted one-out-of-many proof `D_i = εW` means Δ holds member `i`'s program, unless the prover's values form an explicit nontrivial relation `∑_t v_t g_t = sW` among the Pedersen generators. One member is the Schnorr gate. |
| Corollary (Non-interference) | `nonInterference` (`NonInterference.lean`); `Engine.nonInterference_engine`, `Zuring.nonInterference_zuring` (`Runtime.lean`); `Export.Toy.nonInterference`, `Export.Zuring.nonInterference`, `Export.Zuring.nonInterference_layout` (`Export/Checks.lean`) | If a program is confined (every program column vanishes outside the runtime's rows) and `k_p` vanishes on every flex row holding port `p`, then acceptance is a function of the host's port values, and that function ignores port `p`. Proved for the delta-runtime engine on any host and for Zuring's full runtime, as transcribed by hand, and for the runtimes read off the exported systems (the toy host and the measured system). For the measured system, with the layout and port wiring of its key, the hypotheses are about the program alone. |
| The corollary **fails without confinement** | `Engine/Zuring.depends_on_host_without_confinement`, `Engine/Zuring.nonInterference_fails` (`Runtime.lean`) | A program that is zero on every runtime row (so `k_p = 0` everywhere) but sets `QR = 1` on one host row `i0` is accepted next to one host trace and rejected next to another. The two traces differ only in the host cell `(ACC, i0 + 1)`. If that cell holds port `p`, acceptance depends on `p`'s value. |
| (P2)(ii): blinding rows | `exists_blinding`, `card_blinding_preimages`, `card_blinding_preimages_eq`, `exists_blinding_shift`, `blinding_tight` (`ZK/Blinding.lean`) | For `ω` a primitive `n`-th root of unity, a column whose blinding rows `B` hold uniform values, and a set `Z` of points outside the domain with `|Z| ≤ |B|`: the blinding values alone reach every vector of values at `Z`, each from exactly `|F|^(|B| − |Z|)` blinding vectors, whatever the other rows hold. So the column's values at `Z` are uniform for every witness. The count is tight: with `|B| < |Z| ≤ n`, the values at `Z` tell some witness rows from zero rows with certainty. |
| (P2)(i): Δ is perfectly hiding | `existsUnique_blind`, `card_blind`, `card_blinds`, `delta_hiding`, `pedersen_shift` (`ZK/Pedersen.lean`) | For `Com(p; b) = ∑_i p_i g_i + b W` in a group where `b ↦ b W` is a bijection, every group element is the commitment to `p` for exactly one blind. With independent uniform blinds, Δ is uniform on `G^m` for every program, and so is every other commitment of the proof. |
| (P2)(iii): the opening of `r` | `honestR_eval_x`, `honestR_eval_x_eq_zero_of_noProps`, `honestR_eval_x_of_quotients`, `exists_rp`, `card_masking`, `masking` (`ZK/Opening.lean`) | The `r` the fork opens (`linearize`, then `add_property`) has `r(x) = 0` for every program, witness and quotient `h` (with properties, for the honest property quotients), so the claimed value `0` is public. In the multiopen, `random_poly` masks `r(x₃)`: for `x ≠ x₃`, `n ≥ 2` and `κ ≠ 0`, `(rp(x), c + κ rp(x₃))` is uniform on `F²` for every `c`. |
| (P2): program hiding, for any proof shape | `translation`, `programHiding`, `simulator`, `rankShift_injective` (`ZK/ProgramHiding.lean`; the model is `ZK/View.lean`) | For a proof shape that satisfies `Shape.Hides` and any two data `d`, `d'` (programs, witnesses, quotients, all arbitrary: no validity needed), a bijection `T` of the prover's randomness with `view d' (T ρ) = view d ρ` for every `ρ`. So every view has as many preimages under `d` as under `d'`, and the simulator is the honest prover on all-zero data. |
| (P2) for the fork | `blindingFactors_ok`, `forkShape_enough`, `forkShape_outside`, `forkShape_hides`, `fork_translation`, `fork_programHiding`, `fork_simulator`, `card_bad_challenges` (`ZK/Fork.lean`) | The proof shape built from a constraint system (advice columns at their queried rotations; each lookup's permuted input at `0, −1`, permuted table at `0`, product at `0, 1`; each permutation product at `0, 1` and, unless it is the last set, `lastRot`; all of them also at `x₃`) with halo2's blinding rows satisfies `Shape.Hides` when `x` and `x₃` are outside the domain and `x ≠ x₃`. So the fork's view hides the program and the witness. These conditions fail for at most a `(2n + 1)/|F|` fraction of the pairs `(x, x₃)`. |
| (K1)–(K3), halo2's `CS.WF`, and the soundness theorems, on the real circuits | `Export.Zuring.cs_K1`…`cs_WF`, `Export.Zuring.fork_knowledgeSound`, `Export.Zuring.props_knowledgeSound`, and the same for `Export.Toy`; `cs_K1`…`cs_WF` for `Export.Orchard`, `Export.ZuringPrivate`, `Export.ZuringAdvice` (`Export/Checks.lean`) | The exported constraint systems of the measured system (Orchard and Zuring), stock Orchard, the toy host and the two variants pass (K1)–(K3) and `CS.WF`, by kernel computation, as the fork's keygen check says (`keygen`). So `fork_knowledgeSound_halo2` and `props_knowledgeSound_halo2` hold for the measured system and the toy host. |
| Conservativity (eq. (1): every `(w, φ)` in the runtime relation gives `w` in A's relation) | `halo2Rel_of_extends`, `halo2Rel_hidden` (`Export/Basic.lean`); `Export.Zuring.orchard_gates`, `orchard_lookups`, `orchard_perm`, `conservative` (`Export/Checks.lean`) | If `A`'s gates and lookups are among `B`'s, with the same usable rows, and `B`'s copy permutation keeps each cycle of `A`'s within one of its own, every witness in `B`'s relation, with any hidden columns, is in `A`'s. Stock Orchard's 193 gate polynomials and 3 lookups are, unchanged, the measured system's first ones, its permutation is the measured system's, and it reads no hidden column, so the measured system is conservative over Orchard, given the copy permutations (a hypothesis about the keys). |
| With conservativity enforced, no program breaks the host: accepting a witness that violates A is a failure of the fork's knowledge soundness | `KnowledgeSound.mono`, `halo2Rel_host`, `host_violation`, `host_violation_subset`, `host_knowledgeSound`, `host_props_knowledgeSound` (`HostSound.lean`) | Knowledge soundness is monotone in the relation. If `A`'s gates and lookups are among `B`'s, with the same `lastRot`, `A` reads no hidden column, and `B`'s copy permutation keeps each cycle of `A`'s within one of its own (what an enforced conservativity check establishes), then a challenge on which the fork's verifier for `B` accepts a prover whose advice violates `A`'s constraints, with some program, is one on which it accepts round-1 polynomials outside `B`'s relation. So for every bounded prover, whatever program it chose, such challenges are at most a `halo2Error` fraction (`B`'s), plus `(K + K·D)/|F|` with `K` properties. |
| … under the host's own key | `Index.withFixed`, `CS.KeyAgree`, `Expr.eval_withFixed`, `halo2Rel_withFixed`, `host_knowledgeSound_stock`, `host_props_knowledgeSound_stock` (`HostSound.lean`) | If the full key and the stock host key (the full key with `A`'s own selector and fixed polynomials) have the same selector and fixed polynomials on every column `A` reads, in its gates, its lookups and its permutation, `A`'s relation is the same under both keys. So the bound holds for `A`'s relation under its own key. |
| … for the measured system | `Export.Zuring.orchard_violation`, `orchard_violation_subset`, `orchard_knowledgeSound`, `orchard_props_knowledgeSound`, `orchard_knowledgeSound_stock`, `orchard_props_knowledgeSound_stock` (`HostSound.lean`) | The measured system's verifier accepts a witness that violates stock Orchard's constraints, with any program, on at most a `halo2Error cs I` fraction of the challenges. Left as hypotheses: the copy refinement (and, for Orchard's relation under its own key, the selector and fixed agreement), and halo2's requirements on the key and the instance. `orchard_knowledgeSound_key` (`KeyGen.lean`) derives the copy refinement from both copy permutations being key generation's for the exported copies. |
| The runtime's structure; the hand transcription | `Export.Zuring.runtime_wf`, `runtime_gates`, `runtime_lookups`, `slotCopies_eq`, `runtime_reads`; `Export.Toy.runtime_wf`, `gates_eq`, `lookups_eq` (`Export/Checks.lean`) | The runtimes read off the exported systems (the gates and lookup inputs after the host's) pass `Runtime.wf`. They are the hand transcription of `Runtime.lean`, syntactically: exactly for the toy host, and for the measured system at Orchard's own `S_0` and `1/2` and with `q_flex`, `q_hash` and the slot's selectors renumbered as in the real system. The tail copies of the key's assembly are `Zuring.tailCopies`. |
| The layout | `Export.Zuring.placed`, `port_wiring`, `guard`, `Export.Toy.placed` (`Export/Checks.lean`) | From the key's assembly: every runtime switch is on only on the flex rows and the slot (`Runtime.Placed`), flex row `r` holds port `r mod 9` (copied from one fixed advice cell of Orchard per port), and free rows separate Orchard's last row (1771) from the first flex row (1780), while every Orchard gate has a selector factor and reads at most one row ahead. |
| Zero knowledge with the real `t` | `Export.Zuring.advRots_card`, `blindingFactors_eq`, `forkShape_enough`, `programHiding` (`Export/Checks.lean`) | On the exported measured system, the model's queries of each advice column are Rust's `num_advice_queries`, and `ZK.blindingFactors` is Rust's `blinding_factors()` (5); so halo2's rule and `fork_programHiding` hold with the real `t`. |
| The paper's runtime next to a host | `runtime_sound`, `runtime_complete` (`RuntimeDEA.lean`) | With confinement, the runtime's constraints next to a host trace give the host's relation and the program's acceptance of the trace's port values, and whatever the program accepts on a trace's ports, the runtime accepts next to it. Without confinement this fails (`Runtime.lean`'s counterexample). |
| … the paper's runtime, tied to halo2's relation | `eval_envAt_rowsOf`, `Halo2Runtime.sat`, `Halo2Runtime.runsWith`, `Halo2Runtime.sound`, `Halo2Runtime.knowledgeSound` (`RuntimeHalo2.lean`); `Export.Zuring.halo2Runtime`, `Export.Zuring.halo2Rel_runtime`, `Export.Zuring.runtime_knowledgeSound` | Read on the rows of a prover's polynomials (the advice on the whole domain, the program on the usable rows, since the fork blinds the rows after them), halo2's relation for a system gives its runtime's constraints next to the host, with no condition on the program: the gates on the active rows, the lookup on every row, the copies and the port wiring. So halo2's proved knowledge soundness carries over to the program's relation, for every confined program. For the measured system: except on a `halo2Error` fraction of the challenges, the fork's verifier accepts only provers whose advice satisfies stock Orchard's constraints and whose program, if confined, accepts the advice's port values. Four facts about the key, which the export doesn't carry, are hypotheses: its copy permutation joins the copies the runtime's region makes, its switch columns are the layout's, the rows of its Sinsemilla table columns are the table's, and its usable rows hold the runtime's region. |
| … the key, as key generation makes it | `CopyPerm.joins`, `CopyPerm.refine` (`KeyGen.lean`); `Export.Zuring.KeyOf`, `copies_eq`, `orchard_knowledgeSound_key`, `runtime_knowledgeSound_key` | The facts about the measured key that `RuntimeHalo2.lean` and conservativity assume, derived from one hypothesis (`KeyOf`): the key is what key generation makes of the exported layout. Its domain has 2¹¹ rows; both copy permutations' cycles are the classes of the cells the exported copies join (halo2's `Assembly::copy` merges two cycles at each copy); the runtime's switch columns hold the layout's values; and the generator table holds `(i, S_i)` on Sinsemilla's 1024 rows, then row 0's values. Decided by kernel computation: the measured system's 3,167 copies are stock Orchard's 2,964, then the runtime's 203, all between usable cells of the permutation. So the runtime's four facts and conservativity's copy refinement follow, for Orchard's own generators (`genS`). |

`Counting.lean` holds the tools: Schwartz–Zippel in one variable (a nonzero polynomial of degree
`d` has at most `d` roots in `F`) and counting over products by fibers.

### halo2's soundness

The error is `halo2Error = (N − 1 + D_E)/|F| + (u(K − 1) + 4u)/|F| + 3Wu/|F|`, with `N` the number
of constraints the verifier folds, `D_E = max(D(n − 1), n + d·n)` for `D` the largest leaf degree
of a constraint, `u = n + lastRot` the usable rows, `K` the widest lookup and `W` the number of
permutation columns. The vanishing argument's error is counted once. The failing gate, lookup row
or cell multiset depends only on the round-1 polynomials, so it is fixed before any challenge and
no bad set is a union over rows or lookups.

It holds over any finite field, using these field-generic lemmas of
[Ironwood](https://github.com/zcash/ironwood): `Zcash.Snark.prod_eq_or_factor_eq_zero` and
`Zcash.Snark.chunkedGrandProduct_eq_or_cell_eq_zero` (telescoping the running products),
`Zcash.Snark.run_structure` (the lookup's permuted columns), `Zcash.Snark.card_eval_prod_eq_le`
(univariate Schwartz–Zippel for products of linear factors), and
`Zcash.Snark.perm_copy_constraints` (from the multiset of pairs to the copy constraints).
Ironwood's lemmas for the multiset steps themselves are stated over the Pallas field `Fp`, and
ask `β` to avoid the roots of every coefficient, so the multiset steps here are proved over any
field with linear bad sets.

### Non-interference needs confinement

An earlier version of the paper stated the corollary with `k_p = 0` as its only hypothesis,
arguing that "a program reaches A only through ports". In the code this is not true by itself.
The runtime's lookup (`configure_range_lookup` in delta-runtime, and the Sinsemilla lookup in
`zuring-runtime/src/v2/circuit.rs`) applies on every row, and only the hidden columns `QW` and
`QR` switch it on, not a public column like `q_flex`. A program with `QR ≠ 0` on one of the
host's rows therefore makes the lookup check `-2^10 · A2[i0 + 1] ∈ {0, …, 2^10 − 1}`, a
constraint on the host's own cell, without any port. With confinement (the `confined_to_region`
property) the hidden columns vanish on the host's rows, the lookup there checks only the
constant entry `t0`, and the argument goes through.

So the corollary requires confinement as well as `k_p = 0`, as the paper now states. One package
proves both, as two property arguments (`never_reads_port` and `confined_to_region`). Theorem
(Property arguments) and `random_combination` then give, except with negligible probability,
exactly the hypotheses of `nonInterference`; that composition is by hand, not one Lean theorem.
The alternative fix is in the code: multiply `QW` and `QR` by `q_flex + q_hash` inside the
lookup's input, so that off the runtime's rows it always looks up the table's row 0. That
changes the runtime's key.

What the model assumes about the host: its own gates don't read the runtime's cells. For the
measured system, `Export.Zuring.guard` checks what ensures this on the key's layout: Orchard's
cells end at row 1771, the runtime's start at row 1780, and every Orchard gate has a selector
factor (so it is off past Orchard's rows) and reads at most one row ahead. That the selectors are
off past row 1771 is the exporter's reading of the layout, not a Lean computation, and Orchard's
lookups are not covered. The host's trace is otherwise arbitrary. For Orchard, the cells in column
A2 include Sinsemilla running sums of hashed notes, which depend on port values such as ψ; that
link is not mechanized.

### Zero knowledge (program hiding)

**The model** (`ZK/View.lean`). One proof, at the level of the PIOP plus the multiopen argument,
with the challenges fixed: an honest verifier draws them independently of the prover's
randomness, so a statement for every challenge is a statement about their joint distribution.

- The *shape* (`Shape`): the blinded polynomials, each with its blinding rows, the points where
  the proof contains its value (its rotations of `x`) and its round; the public polynomials; and
  the multiopen's point sets, with each polynomial's coefficient in `q_S = ∑_k x₁^k p_k`. `r` and
  `random_poly` share one point set.
- The prover's *data* (`Data`): the rows of every blinded polynomial outside its blinding rows,
  as arbitrary functions of the blinding values of earlier rounds; `r`; and the polynomial
  behind every commitment (Δ's hidden columns, the property quotients, the quotient's pieces,
  the blinded polynomials, `random_poly`, the multiopen's `q'`), as arbitrary functions of the
  randomness drawn before it. Nothing assumes a valid witness.
- The *randomness* (`Rand`): the blinding values, `random_poly`'s `n` coefficients and one blind
  per commitment, all uniform.
- The *view* (`view`): every commitment, every blinded polynomial's value at its points,
  `random_eval = rp(x)`, and `q_S(x₃)` for every point set `S`. Hidden polynomials enter only
  through Δ and `r`.

**The hypotheses** (`Shape.Hides`): `ω` is a primitive `n`-th root of unity; every point where a
blinded polynomial is revealed, `x₃` included, is outside the domain; every blinded polynomial
has at least as many blinding rows as such points; `x ≠ x₃` and `n ≥ 2`; `random_poly` has a
nonzero coefficient in `r`'s point set, and neither of them is in another point set.

**The proof** (`translation`). Shift each blinded polynomial's blinding values, round by round,
so that it keeps its value at every point where it is revealed (`exists_blinding_shift`); shift
`random_poly` by a polynomial that is `0` at `x` and makes up for the change of `r(x₃)`
(`exists_rp`); shift every blind so that every commitment stays the same (`pedersen_shift`).
Each shift depends only on randomness drawn earlier, so the map is injective, hence a bijection.

**The simulator** (`simulator`, `fork_simulator`): the honest prover run on the all-zero data,
which needs neither the program nor the witness. Its view has exactly the distribution of the
real one whenever the conditions hold. For the fork, besides `ω` being a primitive `n`-th root of
unity and `n ≥ t + 1`, they are `x` and `x₃` outside the domain and `x ≠ x₃`, which fail for at
most a `(2n + 1)/|F|` fraction of the pairs `(x, x₃)` (`card_bad_challenges`). That fraction,
and the IPA's own simulation, are the simulation error.

**The fork** (`ZK/Fork.lean`). The shape is built from a `CS` with `nA` advice columns:

| Blinded polynomial | Rotations of `x` | Blinding rows | Round |
|---|---|---|---|
| advice column `c` | its queries (`CS.advRots`) | last `t + 1` | 0 |
| lookup `k`'s permuted input | `0`, `−1` | last `t + 1` | 1 |
| lookup `k`'s permuted table | `0` | last `t + 1` | 1 |
| lookup `k`'s product | `0`, `1` | last `t` | 2 |
| permutation set `s`'s product | `0`, `1`, and `lastRot` unless `s` is the last set | last `t` | 2 |

Each is also revealed at `x₃`. `random_poly` and `r` are in the point set `{x}`, with
`random_poly`'s coefficient `1` because it is the last query; the other coefficients are
arbitrary. halo2's rule follows (`forkShape_enough`): if `t` is at least the number of queries
of every advice column and at least 4, every blinded polynomial has at least as many blinding
rows as points where it is revealed. halo2's `t = max(3, max advice queries) + 2` is such a `t`
(`blindingFactors_ok`), so `fork_programHiding` holds for every `n ≥ t + 1`.

**What this sharpens in the paper's (P2) argument.**

- The multiopen reveals `q_S(x₃)` for every point set `S`. These values are not functions of the
  commitments and the claimed values, as (iii) has it: they combine the values at `x₃` of every
  polynomial opened at `S`. They are uniform because of the prover's other randomness, not
  because of the multiopen or the IPA (whose own random polynomial, `s_poly` in
  `src/poly/commitment/prover.rs`, randomizes only the final opening): for the blinded
  polynomials, the blinding rows cover `x₃` (halo2's "+1 for `x₃`"); for `{x}`, the set that
  contains `r` (in plain halo2, `h`), `random_poly` masks `r(x₃)`.
- The count that matters is one blinding row per distinct point where a polynomial is revealed,
  `x₃` included, and it applies to the lookups' and the permutation's polynomials as well as to
  the advice columns that (ii) mentions. Advice columns are revealed at no more than
  `max advice queries + 1` points and have `t + 1` rows; the products at no more than four points
  (`x`, `xω`, `x ω^last`, `x₃`) and have `t` rows. `t ≥ max(max advice queries, 4)` suffices, so
  halo2's `t` leaves two rows to spare in the advice columns and at least one elsewhere. Per
  polynomial the count is tight (`blinding_tight`): one revealed point more than blinding rows,
  and its values tell some witness from the zero witness.
- `random_poly` masks `r(x₃)` only if `x ≠ x₃` and `n ≥ 2`, and only because it is in `r`'s point
  set: it is queried at `x` only, like `r`, and as the last query its coefficient is `1`.
- "Up to halo2's own simulation error": the PIOP-plus-multiopen view is simulated perfectly
  unless `x` or `x₃` is in the domain or `x = x₃`, which has probability at most `(2n + 1)/|F|`.
  `x₃ = x ω^r` for a queried rotation does no harm: the polynomial is then revealed at fewer
  points.
- `r(x) = 0` holds by construction for the linearized part. With properties, it also needs each
  property quotient to be exact, which the honest prover ensures by aborting when a property
  fails. The property quotients and the quotient's pieces, which (P2) doesn't mention, are hidden
  like Δ: fresh blinds, and they enter only `r`.

## The runtime next to a host

The paper's runtime is the engine's flex rows next to a host circuit. `RuntimeDEA.lean` states
what it accepts as relations: the host's constraints and the runtime's next to a host trace
(`Runtime.RunsWith`), and what the program accepts on port values (`Runtime.ProgAccepts`). With
confinement the first gives the second (`runtime_sound`), and whatever the program accepts, the
runtime accepts next to the host (`runtime_complete`). `RuntimeHalo2.lean` and `KeyGen.lean` tie
this to halo2's relation for the measured system. The program picks coefficients for a universal
row, so every value means something, and the only risk is the program reaching the host's cells:
confinement, a hypothesis, rules that out, and it is needed (`Engine.nonInterference_fails`).
halo2's knowledge soundness is proved (`DeltaLean/Halo2/`), with the key assumed to be key
generation's (`KeyOf`).

## The exported constraint systems

`halo2_proofs/src/plonk/fingerprint/delta_lean.rs` (halo2's `unstable-verifier-fingerprint`
dev tooling) writes a halo2 `ConstraintSystem<Fp>`, as `Circuit::configure` leaves it, as a Lean
value `cs : CS Fp m` over Ironwood's `Zcash.Arithmetic.Fp` (the Pallas base field):

- every gate polynomial in order, after a comment naming its gate and constraint; a selector is
  `.selector s` (selectors are exported before key generation compresses them), a query of hidden
  column `j` (its position among the hidden columns) is `.hidden j r`, and other queries are
  `.fixed`, `.advice` and `.inst` with their column index and rotation;
- every lookup's input and table expressions;
- the permutation's columns, in chunks of `cs_degree - 2`. halo2's permutation prover and verifier
  chunk by the verifying key's `cs_degree`, computed after selector compression, so the exporter
  takes it from `keygen_vk`'s key; for all five systems it is 9, the degree before compression;
- `lastRot = -(blinding_factors() + 1)` and `delta = Fp::DELTA`; field constants are canonical
  decimal numerals.

Each file also records what the checks compare with Rust: the numbers of columns,
`blinding_factors()`, each advice column's `num_advice_queries`, the degrees before and after
selector compression, how many gate polynomials and lookups come first from the host, and whether
`check_hidden_columns` (the fork's keygen checks) accepts the system. The measured system's and
the toy host's files add named columns and constants of the circuit and, from synthesizing the
circuit as key generation does, the rows where the runtime's switches are on, the copies the
runtime's region makes, and the last row of the host's cells. A system with no hidden column is a
value of `CS Fp m` for every `m`.

| File (`DeltaLean/Export/`) | Circuit | Hidden columns | Gate polynomials | Lookups |
|---|---|---|---|---|
| `Zuring.lean` | the measured system: Orchard's Action circuit with runtime v2 (`V2Circuit`) | 24 | 213: Orchard's 193, then the runtime's 20 | 4: Orchard's 3, then the runtime's |
| `Orchard.lean` | stock Orchard, configured by the fork (the same column numbering) | 0 | 193 | 3 |
| `ZuringPrivate.lean` | two-sided privacy (`V2PrivateCircuit`) | 28, the last 4 private | 224 | 4 |
| `ZuringAdvice.lean` | the ablation (`V2AdviceCircuit`): the program in 24 advice columns | 0 | 213 | 4 |
| `Toy.lean` | the toy host (`ToyCircuit` in `delta-runtime/tests/toy_host.rs`) | 24 | 13 | 1 |

`Zuring.lean` and `Orchard.lean` also hold every copy their synthesis makes (3,167 and 2,964), and
`Zuring.lean` the generator table (`sinsemillaS`, checked by the exporter against the layout) and
`k`, for `KeyGen.lean`.

To regenerate them, from the root of the Rust workspace:

```bash
cargo test --release -p zuring-runtime --test export_lean -- --ignored   # Zuring, Orchard and the variants
cargo test --release -p delta-runtime --test toy_host -- --ignored       # Toy
```

The tests write to `$DELTA_LEAN_EXPORT_DIR` if it is set, else to this project's
`DeltaLean/Export/` if it sits next to the Rust workspace (as `lean/` inside it or as
`../delta-lean/`), else to `out/delta-lean/` in the workspace. The output is deterministic.

`DeltaLean/Export/Checks.lean` checks them by kernel computation (`decide +kernel` on Boolean
checks or decidable equalities; no field arithmetic is evaluated, and `native_decide` is never
used), with the tools of `DeltaLean/Export/Basic.lean`. What the checks found:

- **(K1)–(K3) and `CS.WF`** hold for all five systems, and Rust's `check_hidden_columns` accepts
  all five.
- **Conservativity.** Orchard's 193 gate polynomials and 3 lookups are the measured system's
  first ones, constant for constant; the permutation (instance column 0, advice columns 0–9, fixed
  columns 3, 8, 9, 10, in sets of at most 7) is the same; and so is the last usable row, `-6`:
  every advice column has the same number of queries in both systems, so the runtime changes no
  blinding factor. The hypothesis that remains is about the keys: the measured system's copy
  permutation keeps each cycle of Orchard's within one of its own.
- **The hand transcription** of `Runtime.lean` is exact. The toy host's gates and lookup input are
  `Engine.flexGates` and `Engine.word`, once the model's selector 4 (`s_start`, the gate that starts
  the registers at zero) is renumbered as the toy's selector 0. The measured system's runtime gates
  and lookup inputs are `Engine.flexGates ++ Zuring.slotGates` and
  `[Engine.word, Zuring.xIn s0x, Zuring.yIn s0y twoInv]` with Orchard's `SINSEMILLA_S[0]` and
  `TWO_INV`, once the model's fixed columns 0, 1 and selectors 0–4 are renumbered as `q_flex` = 14,
  `q_hash` = 15 and selectors 56–60; the runtime's
  lookup uses the table columns of Orchard's Sinsemilla lookups; and the copies of the runtime's
  region other than the port wiring are `Zuring.tailCopies`. Both runtimes pass `Runtime.wf`.
- **The layout.** `q_flex` is on rows 1780–1979, `s_start` on 1780, `q_hash` on 1981–2032, and the
  slot's selectors on 1981, 1981–2031, 2032 and 2033, all within the flex rows and the slot; flex row `r` holds
  port `r mod 9`, each port copied from one advice cell of Orchard (rows 1741–1767); Orchard's own
  cells end at row 1771.
- **Zero knowledge.** The advice columns' query counts are `[2, 3, 2, 2, 2, 2, 3, 3, 3, 3]` both in
  Rust and in the model's `CS.advRots`, so `ZK.blindingFactors` is Rust's `t = 5`.

**Orchard's soundness, for every program** (`DeltaLean/HostSound.lean`). With conservativity
enforced, the only way to make the measured system's verifier accept a witness that violates stock
Orchard's constraints is a failure of its own knowledge soundness: if it accepts such a witness,
with any program in the hidden columns, it has accepted round-1 polynomials outside the measured
system's relation (`Export.Zuring.orchard_violation`, `orchard_violation_subset`). So this happens
on at most a `halo2Error cs I` fraction of the challenges, whatever program the prover chose
(`Export.Zuring.orchard_knowledgeSound`), and properties don't help
(`orchard_props_knowledgeSound`). The inclusion of Orchard's gates and lookups, its reading no
hidden column and the same `lastRot` are checked above. The hypotheses left are the copy
refinement and halo2's requirements on the key and the instance. `orchard_knowledgeSound_stock`
states the bound for Orchard's relation under stock Orchard's own key, given that the measured
key's selector and fixed polynomials on the columns Orchard reads are the stock key's
(`CS.KeyAgree`). A conservativity check enforced at key generation would establish both the copy
refinement and that agreement.

## What is assumed, not proved

- **halo2's PIOP is no longer assumed.** `fork_knowledgeSound` and `props_knowledgeSound` still
  take `KnowledgeSound (acceptH2 …) rel … ε` as a hypothesis, for any relation `rel` of the
  first-round polynomials. `halo2_knowledgeSound` proves it for `rel = Halo2Rel` and
  `ε = halo2Error`, and `fork_knowledgeSound_halo2` and `props_knowledgeSound_halo2` compose the
  two. What that proof takes as hypotheses instead:
  - **the verifying key `I`**: `Index.Degrees` (`ω^n = 1`, and the selector, fixed and
    verifier-known polynomials have degree below `n`); `Index.Rows` for `u = n + lastRot`
    (`u < n`, `ℓ_0(1) ≠ 0`, `ℓ_last(ω^u) ≠ 0`, and `1 − (ℓ_last + ℓ_blind) ≠ 0` on the usable rows);
    and `Index.Copies` for the copy permutation `σ` (`ω^lastRot = ω^u`, `known 3` is `X` on the
    usable rows, `σ_col(ω^row)` is the name `δ^c ω^r` of the cell `σ` sends `(col, row)` to, and
    those names are distinct). These are what halo2's key generation produces; they are not
    derived from a model of it.
  - **the constraint system**: `CS.WF` (gate and lookup expressions read round-1 columns only,
    and each lookup has as many input expressions as table expressions). For the exported
    systems it is checked, with (K1)–(K3).
  - **the instance polynomials** have degree below `n`, and the provers send polynomials within
    the commitments' degree bounds (`Prover.Bounded`).

  The paper's `R_rt` (the constraints hold for the witness `w` in the advice and the program `φ`
  in the hidden columns) is `Halo2Rel`.
- **The export** (`DeltaLean/Export/`): that `fingerprint/delta_lean.rs` prints halo2's
  `ConstraintSystem` faithfully (each `Expression` node as the `Expr` constructor of the same name,
  the permutation's sets as halo2 chunks them) and records the layout as key generation's assembly
  would (it synthesizes the circuit with the same floor planner and row checks). Beyond the checks,
  the corollaries for the real systems keep these hypotheses: for conservativity, that the
  measured system's copy permutation keeps each cycle of Orchard's within one of its own (the
  keys' permutations are not exported; `KeyGen.lean` derives it from both being key generation's
  for the exported copies), and, for Orchard's relation under its own key, that the
  two keys have the same selector and fixed polynomials on the columns Orchard reads
  (`CS.KeyAgree`; the keys' fixed columns are not exported); for non-interference, that the
  Sinsemilla table's row 0 is `(0, S_0)` (`hS`; `KeyGen.lean` uses the exported table, whose
  layout the exporter checks: index `i` and `S_i` on 1024 rows, then row 0's values) and, for
  `Export.Zuring.nonInterference` with an arbitrary layout, the layout facts, which
  `Export.Zuring.nonInterference_layout` discharges for the key's own layout.
- **The runtime's soundness** (`RuntimeDEA.lean`) composes with halo2's knowledge soundness,
  which is proved. For the paper's runtime on halo2 (`RuntimeHalo2.lean`), `KeyGen.lean` derives the facts
  about the measured key from one hypothesis, `KeyOf`: the key is what key generation makes of the
  exported layout (its domain's size, both copy permutations' cycles, its switch and table
  columns' values). The key's own polynomials aren't exported, so that it is key generation's
  output stays assumed.
- **Compilation**: the IPA polynomial commitment is extractable in the algebraic group model with
  a random oracle [BCMS20], and Fiat–Shamir. These turn the PIOP statements into statements about
  the non-interactive argument.
- **The one-out-of-many proof's soundness** (it yields `i` and `ε` with `D_i = εW`) and the
  **discrete-logarithm assumption** (no adversary outputs the relation `setGate_sound` exhibits).
- **Zero knowledge** is covered at the level of the PIOP plus the multiopen argument
  (`DeltaLean/ZK/`): (P2) and program hiding. Still assumed: the IPA opening is honest-verifier
  zero-knowledge (its transcript can be simulated from the commitment it opens, the point `x₃`
  and the value, all functions of the view; for a valid witness, the verifier's `[r]` commits to
  the prover's `r`, so the IPA proves a true statement); Fiat–Shamir in the random-oracle model;
  and the prover samples its randomness uniformly and afresh for every proof (a caller of
  `create_proof_with_hidden_blinds` must too). Unlinkability and (G3) are not covered.

## How the model matches the fork

| Lean | Fork (`halo2_proofs/src/plonk/…`) |
|---|---|
| `Expr` | `circuit::Expression`, with a query of a hidden fixed column as its own leaf `hidden j r` |
| `Expr.hdeg`, `Expr.rot0`, `K1`, `K2`, `K3` | `ConstraintSystem::check_hidden_columns` (`circuit.rs`) |
| `LinearForm`, `Expr.evalForm` | `hidden::LinearForm` (including its `nonlinear` flag and the two-sided `Mul` rule), `evaluate_form`, `fixed_forms` |
| `foldForms`, `forkForm`, `rValue`, `acceptFork` | `vanishing::verifier::verify_linearized`, and the forms built in `verifier.rs` |
| `foldY`, `vanishingValue`, `acceptH2` | halo2's `expected_h_eval` fold and vanishing check |
| `lookupConstraints`, `compress` | `lookup::verifier::lookup_expressions` |
| `permConstraints` | `permutation::verifier::expressions` |
| `constraints` | the order in `verifier.rs`: gates, permutation, lookups |
| `Property`, `PProver`, `acceptProps` | `hidden::HiddenProperty` (`lambdas` for `Random`), and in `verifier.rs` the property `β` after Δ, the quotients `Q_k` before the instance, and the property `γ` after every evaluation |
| `com`, `gateD` | `delta-runtime/src/gate.rs`, `setgate.rs` (`D = ∑_j α^j (Δ_j − C*_j)`) |
| `CS` values in `DeltaLean/Export/` | `ConstraintSystem` after `Circuit::configure`, exported by `fingerprint/delta_lean.rs` (see [The exported constraint systems](#the-exported-constraint-systems)) |
| `Engine.flexGates`, `Engine.word` | `delta-runtime/src/circuit.rs`: `configure_flex_gates`, `configure_range_lookup`; transcribed by hand, and checked equal to the export (`Export.Toy.gates_eq`, `Export.Toy.lookups_eq`, `Export.Zuring.runtime_gates`, `Export.Zuring.runtime_lookups`) |
| `Zuring.slotGates`, `Zuring.xIn`, `Zuring.yIn`, `Zuring.tailCopies` | `zuring-runtime/src/v2/circuit.rs`: the Sinsemilla slot's gates, Orchard's combined lookup, the tail-to-slot copies; checked equal to the export (`Export.Zuring.runtime_gates`, `runtime_lookups`, `slotCopies_eq`) |
| `Runtime.wf` (checked by `rfl` on the transcription, by `decide +kernel` on the exported runtimes) | the structural facts the theorem needs: every gate has a `q_flex` or selector factor, advice is read at rotations 0 and 1 only, and the PORT column is read only as `k_p · port` |
| `Layout`, `Wiring`, `Runtime.Placed` (`Export.Zuring.layout`, `wiring`, `placed`) | the key's assembly: where `q_flex`, `q_hash` and the slot's selectors are on, and the copies into the PORT cells (`assign_runtime`, `assign_flex`) |
| `fill`, `colPoly`, `forkBlind`, `lastRows` | the blinding rows: advice rows from `n − (t + 1)` on (`prover.rs`, `unusable_rows_start`); `t + 1` random rows in each permuted column (`lookup/prover.rs`, `permute_expression_pair`); `t` in each lookup product (`commit_product`) and each permutation product (`permutation/prover.rs`, `commit`); columns are committed through `lagrange_to_coeff` |
| `CS.advRots`, `maxAdvQueries`, `blindingFactors` | `advice_queries` and `num_advice_queries` (`query_advice_index`; `enable_equality` adds rotation 0), `blinding_factors()` (`circuit.rs`); equal on the exported systems (`Export.Zuring.advRots_card`, `blindingFactors_eq`) |
| `forkRots` | the advice queries at `rotate_omega(x, at)` (`prover.rs`); lookup `Evaluated::open` (product at `x` and `xω`, permuted input at `x` and `xω⁻¹`, permuted table at `x`); permutation `Evaluated::open` (`x`, `xω`, and `x ω^{−(t+1)}` for all sets but the last) |
| `forkRank`, `Shape.Earlier` | the rounds: advice, then after `θ` `commit_permuted`, then after `β`, `γ` the products |
| `pedersen`, `ComIdx`, `Rand` | `commit` and `commit_lagrange` with a fresh uniform `Blind` for every commitment: advice, Δ (`hidden_blinds`, or the caller's in `create_proof_with_hidden_blinds`), the property quotients, the permuted columns, the products, `random_poly`, the pieces of `h` (`vanishing/prover.rs`, `construct`), `q'` (`src/poly/multiopen/prover.rs`) |
| `finPoly`, `View.re` | `vanishing/prover.rs`: `random_poly` with `n` uniform coefficients (`commit`), `random_eval` (`evaluate`) |
| `hCombined`, `honestR`, `ForkKey.lin` | `vanishing/prover.rs`: `h_poly = ∑_t x^{tn} h_t` (`evaluate`), `linearize`, `add_property`; the coefficients `c_j` from `fixed_forms`, `evaluate_form` and the fold in `prover.rs`, which `verify_linearized` repeats |
| `qOf`, `View.u`, `forkShape` (`sr = {x}`, `cRP = 1`) | `src/poly/multiopen/prover.rs`: `q_S = ∑_k x₁^k p_k` folded in query order, `q'` with a fresh blind, `q_S(x₃)` for every set; `construct_intermediate_sets` (`src/poly/multiopen.rs`) groups the polynomials by point set; `r` and then `random_poly`, both at `x` only, are the last queries (`vanishing/prover.rs`, `open`; the query chain in `prover.rs`) |
| `View` (no value of a hidden column) | `verifier.rs` reads no evaluation of a hidden column, and the prover leaves hidden columns out of its openings (`prover.rs`) |
| `Runtime.RunsWith`, `Runtime.ProgAccepts` (`RuntimeDEA.lean`) | the runtime model of `NonInterference.lean` and `Runtime.lean` |
| `rowsOf`, `hiddenRows`, `Halo2Runtime`, `KeyLayout`, `Joins` (`RuntimeHalo2.lean`) | a row is a polynomial's value at `ω^i`; the program is the hidden columns' usable rows, the fork blinding the rows after them (`ZK/`); the key's copy permutation, switch columns and Sinsemilla table, which the export doesn't carry |
| `Joined`, `CopyPerm`, `Export.Zuring.KeyOf`, `tableRow` (`KeyGen.lean`) | halo2's key generation: `permutation::keygen::Assembly::copy` (merging two cycles), `Assembly::assign_fixed` and `fill_from_row` (fixed values, table padding with row 0's); the exported `copies`, `sinsemillaS` and `k` (`zuring-runtime/tests/export_lean.rs`) |

Simplifications of the model, none of which helps a cheating prover:

- One proof per transcript (halo2 can batch several).
- Provers are deterministic and send polynomials within the commitment's degree bounds
  (`Prover.Bounded`). A randomized prover is a mixture of deterministic ones.
- halo2 checks `h(x) = (∑_i y^i g_i(x)) / (x^n − 1)` and so also rejects `x` in the domain. The
  model checks `∑_i y^i g_i(x) = (x^n − 1) h(x)`, the polynomial identity at `x` that the
  soundness argument is about.
- The soundness model leaves out the random polynomial that halo2 adds for zero knowledge; the
  zero-knowledge model has it.
- Selectors are evaluated like fixed columns, as halo2 does after compressing them.
- Properties may carry a public template `T`. The fork implements `T = 0`, which is what the
  paper measures.

Simplifications of the zero-knowledge model, none of which helps a distinguisher:

- One circuit per proof. Several circuits only add blinded polynomials of the same kinds, each
  with its own blinding rows, which the abstract shape allows.
- The challenges are fixed, and the theorems hold for every challenge that meets the
  conditions. An honest verifier's challenges are independent of the prover's randomness.
- The view leaves out the values of the public polynomials (fixed and instance columns, the σ
  polynomials), which a distinguisher computes from the statement and the key, and the IPA
  transcript, which is assumed simulatable from the view.
- The multiopen's coefficients other than `random_poly`'s (powers of `x₁` in the fork) and the
  function that computes `q'` from the `q_S` are arbitrary: the theorems hold for all of them.
- The data are arbitrary functions of earlier randomness, which covers what the honest prover
  computes (the sorted permuted columns, the grand products, the quotient) for every program
  and witness, and more.
- A private hidden column (A's parameters, committed once in the verifying key) is modeled like
  Δ_j: for one proof, the key's commitment is part of the view, with its blind drawn at key
  generation. Across proofs it is the same commitment, which concerns linkability, not B's
  program.
- The group is an `F`-module in which `b ↦ b W` is a bijection, as a group of prime order `|F|`
  with generator `W` is; the generators `g_i` are arbitrary.

## Building

Install [elan](https://github.com/leanprover/elan), the Lean toolchain manager. It installs the
toolchain pinned in `lean-toolchain`, Lean `v4.30.0`. Then, from this directory:

    ./check.sh

`check.sh` runs `lake exe cache get`, which downloads Mathlib's prebuilt modules, and
`lake build`. It fails if a declaration uses `sorry`, or if a result that `Audit.lean` prints
depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. Mathlib is at
`v4.30.0`, the version [Ironwood](https://github.com/zcash/ironwood) uses. Ironwood is a
dependency (`Zcash` in `lakefile.toml`, at commit `ab5d90f`), and `lake-manifest.json` pins
every package at a fixed commit. A first build also compiles about 60 modules of Ironwood and its
dependencies. From an empty cache, on 8 cores, `check.sh` took 8 minutes, with a peak of 7.7 GB of
memory and 3.2 GB of disk. GitHub Actions runs `check.sh` on every push
(`.github/workflows/check.yml`).

Paths to the fork's code in this README, such as `halo2_proofs/…`, refer to the paper's code
artifact (the halo2 fork and the runtime crates), which is separate from this repository.

## License

Licensed under either of the [Apache License, Version 2.0](LICENSE-APACHE) or the
[MIT license](LICENSE-MIT), at your option.
