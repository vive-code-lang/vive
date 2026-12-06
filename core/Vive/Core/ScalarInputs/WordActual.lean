import Vive.Core.IR.Program

namespace Vive.Core.ScalarInputs

def literalSlot (value : UInt64) := s!"(call word {value})"

def isLiteralSlot (name : String) := "(call word ".isPrefixOf name

/-- Calls cannot write back to the compiler's materialized literals. Index
    their first initializers once if a call needs a value absent from SSA. -/
def literalActuals (p : CheckedProc) : Std.HashMap Nat UInt64 := Id.run do
  let mut wanted : Std.HashSet Nat := {}
  let mut i := p.decl.args.length
  for slot in p.decl.locals do
    if isLiteralSlot slot.name then wanted := wanted.insert i
    i := i + 1
  let mut values : Std.HashMap Nat UInt64 := {}
  for ins in p.code do
    if wanted.isEmpty then break
    if let .step (.set dst (.lit n)) .. := ins then
      if wanted.contains dst then
        wanted := wanted.erase dst
        values := values.insert dst n
  return values

end Vive.Core.ScalarInputs
