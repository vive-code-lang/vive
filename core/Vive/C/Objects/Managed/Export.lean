-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Decode
import Vive.C.Service.Body.Parser
import Vive.C.Resources.Factory.Public

namespace Vive.C.Objects.Managed
open Scalar (Adapter Status Store)
open Service (Profile)

def scalar : Option Contents → Option (Option UInt64)
  | some (.word n) => some (some n)
  | none => some none
  | _ => none

def single (a : Adapter) (arity : Nat) :=
  a.inputs.map Scalar.Variable.mode = List.replicate arity (.u64,false) ∧ a.result = .u64 ∧ a.checks = []
instance : Decidable (single a n) := by unfold single; infer_instance

def stage (n : Nat) (value : Option UInt64) : Store := fun i =>
  if i = n then some ⟨.u64,value.map (fun bits => Int.ofNat bits.toNat),true⟩ else none

/-- Invoke the parsed C scalar adapter with the managed worker's
    own input slots and install the staged scalar on success. -/
def invoke (u : TranslationUnit) (profile : Profile) (symbol : String) (args : List UInt64) (permit : Permit)
    (dest : Nat) (caller : Store) (fuel : Nat) : Option Status := do
  let a ← C.Resources.Factory.wrapper u symbol
  guard (single a args.length)
  let defs := Service.Body.Parser.translationAt u profile
  let init ← Worker.start defs a.target args
  let final ← Worker.run defs init permit fuel
  let (payload,_) ← Worker.observe init final fuel
  let result ← scalar payload
  return a.finish dest caller (.returned (final.code == 1) (stage args.length result))

end Vive.C.Objects.Managed
