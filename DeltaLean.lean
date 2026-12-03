import DeltaLean.Counting
import DeltaLean.Linearization
import DeltaLean.Halo2
import DeltaLean.Relative
import DeltaLean.Properties
import DeltaLean.SetGate
import DeltaLean.NonInterference
import DeltaLean.Runtime
import DeltaLean.Halo2.Vanishing
import DeltaLean.Halo2.Lookup
import DeltaLean.Halo2.Permutation
import DeltaLean.Halo2.Soundness
import DeltaLean.ZK.Blinding
import DeltaLean.ZK.Pedersen
import DeltaLean.ZK.Opening
import DeltaLean.ZK.View
import DeltaLean.ZK.ProgramHiding
import DeltaLean.ZK.Fork
import DeltaLean.Export.Basic
import DeltaLean.Export.Checks
import DeltaLean.HostSound
import DeltaLean.RuntimeDEA
import DeltaLean.RuntimeHalo2
import DeltaLean.KeyGen

/-!
# Delta execution arguments: soundness, program hiding, and halo2's soundness

The construction's soundness at the level of polynomial IOPs, machine-checked, together with
halo2's PIOP soundness (`DeltaLean/Halo2/`), so that the fork's knowledge soundness needs no
assumption about halo2; and its zero knowledge, program hiding, at the level of the PIOP plus the
multiopen argument (`DeltaLean/ZK/`). The model's hypotheses about the real circuits are checked
by kernel computation on their constraint systems, exported from the Rust code
(`DeltaLean/Export/`). See `README.md` for what is proved, what is assumed, and how the model
matches the fork's code.
-/
