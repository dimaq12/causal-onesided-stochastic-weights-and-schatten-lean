import CausalStochastic

/-! Prints the public declarations of the library which are present in the compiled environment. -/

open Lean

run_cmd do
  let env ← getEnv
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if (`CausalStochastic).isPrefixOf env.header.moduleNames[i.toNat]! && !n.isInternalDetail then
        IO.println s!"DECL {env.header.moduleNames[i.toNat]!} {n}"
