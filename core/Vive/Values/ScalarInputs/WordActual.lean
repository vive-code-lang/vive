import Vive.Values.IR.Program

namespace Vive.Values.ScalarInputs

def literalSlot (value : UInt64) := s!"(call word {value})"

def isLiteralSlot (name : String) := name.startsWith "(call word "

/-- Recover a materialized word from its checked initializer. The checker prevents
    calls from writing back to this compiler-owned local. -/
def wordActual? (p : CheckedProc) (actual : Nat) : Option UInt64 := do
  let formals := p.decl.args.length
  guard (formals ≤ actual)
  let slot ← p.decl.locals[actual - formals]?
  guard (isLiteralSlot slot.name)
  p.code.findSome? fun
    | .step (.set dst (.lit n)) .. => if dst == actual then some n else none
    | _ => none

end Vive.Values.ScalarInputs
