-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Statement.Render
import Vive.Core.Native.Instructions
import Vive.Core.Native.ScalarC.Checked

/-! Recover the operand homes from the selected emitter and inspect the
    actual statement text after C jump resolution. -/

namespace Vive.Core.Native

/-- The inspector must accept the exact statement returned by the emitter. -/
structure CheckedStatement (action : Result String) (Evidence : String → Type) where
  text : String
  issued : action = .ok text
  certificate : Evidence text

@[inline] def CheckedStatement.read? {action : Result String} (inspect : ∀ text, Option (Evidence text)) :
    Option (CheckedStatement action Evidence) :=
  match action with
  | .error _ => none
  | .ok text => do return ⟨text,rfl,← inspect text⟩

end Vive.Core.Native

namespace Vive.Core.Native.ScalarC
open Vive.C.Scalar

def homes (e : Emitter) : Homes :=
  ⟨fun i => Parser.parsePlace (e.place i), e.lowWords.contains⟩

def rendered (e : Emitter) (pc dst : Nat) (op : IntOp) (x y : Arg) (yes no : Nat) : Result String := do
  let stmt ← Instructions.emitOp e [] pc (.scalar dst (.integer op x y)) yes no .ordinary
  return C.Statement.renderLines [stmt]

abbrev Emission e pc dst op x y yes no :=
  CheckedStatement (rendered e pc dst op x y yes no) fun text =>
    Certificate (homes e) op x y dst (C.label yes) (C.label no) (Parser.parseFragment text)

def inspect? e pc dst op x y yes no : Option (Emission e pc dst op x y yes no) :=
  CheckedStatement.read? fun text =>
    certify? (homes e) op x y dst (C.label yes) (C.label no) (Parser.parseFragment text)

end Vive.Core.Native.ScalarC
