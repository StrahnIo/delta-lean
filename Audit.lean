import DeltaLean

/-!
# Axiom audit

`lake build` prints the axioms each main result depends on. Every line should list only Lean's
standard axioms `propext`, `Classical.choice` and `Quot.sound`: no `sorryAx` and no axioms of
this project. `ci.sh` fails the build otherwise.
-/

-- Lemma (Linearization) and the fork's linear forms
#print axioms DeltaLean.Expr.evalForm_correct
#print axioms DeltaLean.Expr.evalForm_withHidden
#print axioms DeltaLean.linearization
-- (K1)–(K3) make every folded constraint linear, the lookups' and the permutation's included
#print axioms DeltaLean.constraints_linear
-- The fork's verifier is halo2's verifier; relative knowledge soundness
#print axioms DeltaLean.acceptFork_iff
#print axioms DeltaLean.acceptFork_eq
#print axioms DeltaLean.fork_knowledgeSound
-- Theorem (Property arguments)
#print axioms DeltaLean.props_knowledgeSound
#print axioms DeltaLean.props_knowledgeSound_prob
#print axioms DeltaLean.random_combination
-- Theorem (Set gate) and (G1) for the Schnorr gate
#print axioms DeltaLean.gateD_com
#print axioms DeltaLean.setGate_sound
#print axioms DeltaLean.setGate_bad_card
#print axioms DeltaLean.setGate_soundness
-- Corollary (Non-interference): with confinement it holds; without it, it fails
#print axioms DeltaLean.nonInterference
#print axioms DeltaLean.Engine.runtime_wf
#print axioms DeltaLean.Engine.nonInterference_engine
#print axioms DeltaLean.Engine.depends_on_host_without_confinement
#print axioms DeltaLean.Engine.nonInterference_fails
#print axioms DeltaLean.Zuring.runtime_wf
#print axioms DeltaLean.Zuring.nonInterference_zuring
#print axioms DeltaLean.Zuring.depends_on_host_without_confinement
#print axioms DeltaLean.Zuring.nonInterference_fails
-- halo2's own soundness, proved: the vanishing argument and the gates
#print axioms DeltaLean.acceptH2_iff
#print axioms DeltaLean.card_accept_not_vanish
#print axioms DeltaLean.vanishing_sound
#print axioms DeltaLean.gates_sound
-- halo2's lookup argument
#print axioms DeltaLean.lookup_rows
#print axioms DeltaLean.lookup_chain
#print axioms DeltaLean.card_vanish_not_lookups
#print axioms DeltaLean.lookups_sound
#print axioms DeltaLean.lookups_knowledge
-- halo2's permutation argument
#print axioms DeltaLean.perm_rows
#print axioms DeltaLean.perm_product
#print axioms DeltaLean.card_pair_map_eq_le
#print axioms DeltaLean.perm_chain
#print axioms DeltaLean.card_vanish_not_copies
#print axioms DeltaLean.copies_sound
#print axioms DeltaLean.copies_knowledge
-- halo2's PIOP is knowledge-sound; the fork's, with no halo2 hypothesis
#print axioms DeltaLean.halo2_knowledgeSound
#print axioms DeltaLean.fork_knowledgeSound_halo2
#print axioms DeltaLean.props_knowledgeSound_halo2
-- Zero knowledge: blinding rows
#print axioms DeltaLean.ZK.exists_blinding
#print axioms DeltaLean.ZK.card_blinding_preimages
#print axioms DeltaLean.ZK.card_blinding_preimages_eq
#print axioms DeltaLean.ZK.exists_blinding_shift
#print axioms DeltaLean.ZK.blinding_tight
-- Zero knowledge: Δ and every other commitment hide what they commit to
#print axioms DeltaLean.ZK.existsUnique_blind
#print axioms DeltaLean.ZK.card_blind
#print axioms DeltaLean.ZK.card_blinds
#print axioms DeltaLean.ZK.delta_hiding
#print axioms DeltaLean.ZK.pedersen_shift
-- Zero knowledge: the opening of r (r(x) = 0; random_poly masks r(x₃))
#print axioms DeltaLean.ZK.honestR_eval_x
#print axioms DeltaLean.ZK.honestR_eval_x_eq_zero_of_noProps
#print axioms DeltaLean.ZK.honestR_eval_x_of_quotients
#print axioms DeltaLean.ZK.exists_rp
#print axioms DeltaLean.ZK.card_masking
#print axioms DeltaLean.ZK.masking
-- Zero knowledge: translation, program hiding, the simulator
#print axioms DeltaLean.ZK.rankShift_injective
#print axioms DeltaLean.ZK.translation
#print axioms DeltaLean.ZK.programHiding
#print axioms DeltaLean.ZK.simulator
-- Zero knowledge for the fork's proof: halo2's blinding rule, program hiding, the simulator
#print axioms DeltaLean.ZK.blindingFactors_ok
#print axioms DeltaLean.ZK.forkShape_enough
#print axioms DeltaLean.ZK.forkShape_outside
#print axioms DeltaLean.ZK.forkShape_hides
#print axioms DeltaLean.ZK.fork_translation
#print axioms DeltaLean.ZK.fork_programHiding
#print axioms DeltaLean.ZK.fork_simulator
-- The conditions on the challenges fail with probability at most (2n + 1)/|F|
#print axioms DeltaLean.ZK.card_bad_challenges
-- The exported constraint systems (DeltaLean/Export/), checked by kernel computation:
-- (K1)–(K3) and CS.WF, and the soundness theorems for the real systems
#print axioms DeltaLean.CS.K1_of_k1b
#print axioms DeltaLean.CS.K2_of_k2b
#print axioms DeltaLean.CS.K3_of_k3b
#print axioms DeltaLean.CS.WF_of_wfb
#print axioms DeltaLean.Export.Zuring.cs_K1
#print axioms DeltaLean.Export.Zuring.cs_K2
#print axioms DeltaLean.Export.Zuring.cs_K3
#print axioms DeltaLean.Export.Zuring.cs_WF
#print axioms DeltaLean.Export.Zuring.fork_knowledgeSound
#print axioms DeltaLean.Export.Zuring.props_knowledgeSound
#print axioms DeltaLean.Export.Toy.cs_K1
#print axioms DeltaLean.Export.Toy.cs_K2
#print axioms DeltaLean.Export.Toy.cs_K3
#print axioms DeltaLean.Export.Toy.cs_WF
#print axioms DeltaLean.Export.Toy.fork_knowledgeSound
#print axioms DeltaLean.Export.Toy.props_knowledgeSound
#print axioms DeltaLean.Export.Orchard.cs_K1
#print axioms DeltaLean.Export.Orchard.cs_K2
#print axioms DeltaLean.Export.Orchard.cs_K3
#print axioms DeltaLean.Export.Orchard.cs_WF
#print axioms DeltaLean.Export.ZuringPrivate.cs_K1
#print axioms DeltaLean.Export.ZuringPrivate.cs_K2
#print axioms DeltaLean.Export.ZuringPrivate.cs_K3
#print axioms DeltaLean.Export.ZuringPrivate.cs_WF
#print axioms DeltaLean.Export.ZuringAdvice.cs_K1
#print axioms DeltaLean.Export.ZuringAdvice.cs_K2
#print axioms DeltaLean.Export.ZuringAdvice.cs_K3
#print axioms DeltaLean.Export.ZuringAdvice.cs_WF
-- Conservativity (paper eq. (1)): the general theorem, and Orchard inside the measured system
#print axioms DeltaLean.gatesHold_of_subset
#print axioms DeltaLean.lookupsHold_of_subset
#print axioms DeltaLean.copiesHold_of_embedding
#print axioms DeltaLean.halo2Rel_of_extends
#print axioms DeltaLean.halo2Rel_hidden
#print axioms DeltaLean.Export.Zuring.orchard_gates
#print axioms DeltaLean.Export.Zuring.orchard_lookups
#print axioms DeltaLean.Export.Zuring.orchard_perm
#print axioms DeltaLean.Export.Zuring.orchard_hiddenFree
#print axioms DeltaLean.Export.Zuring.conservative
#print axioms DeltaLean.Export.ZuringPrivate.orchard_prefix
#print axioms DeltaLean.Export.ZuringAdvice.orchard_prefix
-- With conservativity enforced, violating the host is a failure of the fork's knowledge
-- soundness: the event inclusion, the bound for every program, and the host's own key
#print axioms DeltaLean.KnowledgeSound.mono
#print axioms DeltaLean.halo2Rel_host
#print axioms DeltaLean.host_violation
#print axioms DeltaLean.host_violation_subset
#print axioms DeltaLean.host_knowledgeSound
#print axioms DeltaLean.host_props_knowledgeSound
#print axioms DeltaLean.Expr.eval_withFixed
#print axioms DeltaLean.halo2Rel_withFixed
#print axioms DeltaLean.host_knowledgeSound_stock
#print axioms DeltaLean.host_props_knowledgeSound_stock
#print axioms DeltaLean.Export.Zuring.orchard_violation
#print axioms DeltaLean.Export.Zuring.orchard_violation_subset
#print axioms DeltaLean.Export.Zuring.orchard_knowledgeSound
#print axioms DeltaLean.Export.Zuring.orchard_props_knowledgeSound
#print axioms DeltaLean.Export.Zuring.orchard_knowledgeSound_stock
#print axioms DeltaLean.Export.Zuring.orchard_props_knowledgeSound_stock
-- The runtimes: the hand transcription checked, Runtime.wf, non-interference
#print axioms DeltaLean.Export.Toy.gates_eq
#print axioms DeltaLean.Export.Toy.lookups_eq
#print axioms DeltaLean.Export.Toy.runtime_wf
#print axioms DeltaLean.Export.Toy.nonInterference
#print axioms DeltaLean.Export.Zuring.runtime_gates
#print axioms DeltaLean.Export.Zuring.runtime_lookups
#print axioms DeltaLean.Export.Zuring.runtime_table
#print axioms DeltaLean.Export.Zuring.runtime_reads
#print axioms DeltaLean.Export.Zuring.slotCopies_eq
#print axioms DeltaLean.Export.Zuring.runtime_wf
#print axioms DeltaLean.Export.Zuring.runtime_base
#print axioms DeltaLean.Export.Zuring.nonInterference
-- The layout from the key's assembly: the layout facts, the port wiring, the guard row
#print axioms DeltaLean.placed_of_placedb
#print axioms DeltaLean.Export.Toy.placed
#print axioms DeltaLean.Export.Zuring.placed
#print axioms DeltaLean.Export.Zuring.guard
#print axioms DeltaLean.Export.Zuring.port_wiring
#print axioms DeltaLean.Export.Zuring.nonInterference_layout
-- Zero knowledge: halo2's blinding rule with the real t
#print axioms DeltaLean.Export.Zuring.advRots_card
#print axioms DeltaLean.Export.Zuring.maxAdvQueries_eq
#print axioms DeltaLean.Export.Zuring.blindingFactors_eq
#print axioms DeltaLean.Export.Zuring.forkShape_enough
#print axioms DeltaLean.Export.Zuring.programHiding
#print axioms DeltaLean.Export.Orchard.blindingFactors_eq
#print axioms DeltaLean.Export.ZuringPrivate.blindingFactors_eq
#print axioms DeltaLean.Export.ZuringAdvice.blindingFactors_eq
-- The delta runtime next to a host: with confinement, sound and complete
#print axioms DeltaLean.runtime_sound
#print axioms DeltaLean.runtime_complete
-- The paper's runtime on halo2, with halo2's soundness proved: halo2's relation gives the
-- runtime's constraints next to the host, and the fork's knowledge soundness carries over
#print axioms DeltaLean.eval_envAt_rowsOf
#print axioms DeltaLean.rowsOf_eq_of_joins
#print axioms DeltaLean.joins_of_copiesAmong
#print axioms DeltaLean.Halo2Runtime.sat
#print axioms DeltaLean.Halo2Runtime.ports_eq
#print axioms DeltaLean.Halo2Runtime.runsWith
#print axioms DeltaLean.Halo2Runtime.sound
#print axioms DeltaLean.Halo2Runtime.knowledgeSound
#print axioms DeltaLean.Export.Zuring.runtime_rowLocal
#print axioms DeltaLean.Export.Zuring.slotCopies_among
#print axioms DeltaLean.Export.Zuring.port_copies
#print axioms DeltaLean.Export.Zuring.halo2Runtime
#print axioms DeltaLean.Export.Zuring.halo2Rel_runtime
#print axioms DeltaLean.Export.Zuring.runtime_knowledgeSound
-- The key as key generation makes it: the facts about the measured key derived from one
-- hypothesis, with the exported copies and generator table
#print axioms DeltaLean.Joined.mono
#print axioms DeltaLean.CopyPerm.joins
#print axioms DeltaLean.CopyPerm.refine
#print axioms DeltaLean.Export.Zuring.copies_beq
#print axioms DeltaLean.Export.Zuring.copies_eq
#print axioms DeltaLean.Export.Zuring.runtimeCopies_cells
#print axioms DeltaLean.Export.Zuring.KeyOf.rows
#print axioms DeltaLean.Export.Zuring.KeyOf.runtimeJoins
#print axioms DeltaLean.Export.Zuring.KeyOf.refine
#print axioms DeltaLean.Export.Zuring.KeyOf.tableRows_mem
#print axioms DeltaLean.Export.Zuring.KeyOf.halo2Runtime
#print axioms DeltaLean.Export.Zuring.orchard_knowledgeSound_key
#print axioms DeltaLean.Export.Zuring.runtime_knowledgeSound_key
