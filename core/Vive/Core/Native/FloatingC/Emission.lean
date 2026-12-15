-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Block
import Vive.Core.Native.ScalarC.Emission

/-!
# Reading the actual statement emitted for a floating-point instruction

`Emission` binds a validated C fragment to the text from
`Instructions.emitOp`, after jump resolution, using this emitter's
physical homes. The caller supplies the resolved Core instruction
and its two control successors.
-/

namespace Vive.Core.Native.FloatingC

def rendered (e : Emitter) (pc dst : Nat) (op : ScalarInstr) (yes no : Nat) : Result String := do
  let stmt ← Instructions.emitOp e [] pc (.scalar dst op) yes no .ordinary
  return C.Statement.renderLines [stmt]

abbrev Emission e pc dst op yes no :=
  CheckedStatement (rendered e pc dst op yes no)
    (Certificate (ScalarC.homes e) dst op (C.label yes) (C.label no))

def inspect? e pc dst op yes no : Option (Emission e pc dst op yes no) :=
  CheckedStatement.read? (certify? (ScalarC.homes e) dst op (C.label yes) (C.label no))

end Vive.Core.Native.FloatingC
