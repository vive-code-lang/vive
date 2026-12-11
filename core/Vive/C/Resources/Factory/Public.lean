-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Factory.Evaluation
import Vive.C.Scalar.Adapter.Parser
import Vive.C.Scalar.Adapter.Transfer

namespace Vive.C.Resources.Factory
open Scalar (Store Adapter Status)

def wrapper (u : TranslationUnit) (name : String) : Option Adapter :=
  u.definitions.findSome? fun text => (Scalar.Parser.parseAdapter text).filter (·.name == name)

abbrev ScalarCall (a : Adapter) := a.inputs.map Scalar.Variable.mode = [(.u64,false)] ∧ a.result = .u64 ∧ a.checks = []

def stage (w : Option UInt64) : Store := fun i =>
  if i = 1 then some ⟨.u64,w.map (fun n => Int.ofNat n.toNat),true⟩ else none

/-- The scalar wrapper passes the count by value and the writable
    staging slot by address. Its own publication uses the same
    pointer and typed store semantics as the scalar C interpreter. -/
def invoke (u : TranslationUnit) (name header : String) (addr : UInt64) (alloc : Growth.Reallocator) (n : UInt64)
    (dest : Nat) (caller : Store) : Option (Status × Growth.Completion) := do
  let a ← wrapper u name
  guard (ScalarCall a)
  let result ← run u a.target header addr alloc n
  let value := result.output
  return (a.finish dest caller (.returned value.isSome (stage value)),result)

end Vive.C.Resources.Factory
