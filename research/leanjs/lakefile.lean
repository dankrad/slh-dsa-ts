import Lake
open Lake DSL

package recovered_slh_numeric where
  leanOptions := #[⟨`maxHeartbeats, 200000⟩, ⟨`maxRecDepth, 512⟩]

require leanjs from git "https://github.com/telescopebrowser/leanjs" @ "a2eb688944ab71dbe9f91998ad77eeae8816befc"

lean_lib Spec where
  srcDir := "../../formal"

lean_lib Proofs

@[default_target]
lean_lib RecoveredNumeric
