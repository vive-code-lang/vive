-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Instruction
import Vive.Source.Signature

namespace Vive.Source

def Call.bind (call : Call) (name : String) (locals : List String) (arity : Nat) :
    Except String (List String) := do
  let args := call.operands.getD (locals.take arity)
  unless args.length == arity do throw s!"'{name}' expects {arity} arguments"
  return args

end Vive.Source
