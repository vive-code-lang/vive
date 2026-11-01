-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature

namespace Vive.Source

/-- Operands select caller locations in callee order. Omitting the list
    selects the first formals. Capability grants are bound independently. -/
structure Call where
  operands : Option (List String)
  grants : List String
  deriving Repr, Inhabited

def Call.parse (words : List String) : Call := Id.run do
  let explicit := words.head? == some "with"
  let tokens := if explicit then words.drop 1 else words
  let (grants, args) := tokens.partition (·.startsWith "@")
  let operands := if args.isEmpty && !explicit then none else some (if args == ["-"] then [] else args)
  return ⟨operands, grants⟩

def Call.bind (call : Call) (name : String) (locals : List String) (arity : Nat) :
    Except String (List String) := do
  let args := call.operands.getD (locals.take arity)
  unless args.length == arity do throw s!"'{name}' expects {arity} arguments"
  return args

end Vive.Source
