-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Statement.Render
import Vive.Core.Native.Instructions
import Vive.Core.Native.ScalarC.Checked

/-! Recover the operand homes from the selected emitter and inspect the
    actual statement text after C jump resolution. -/

namespace Vive.Core.Native.ScalarC
open Vive.C.Scalar

def homes (e : Emitter) : Homes :=
  ⟨fun i => Parser.parsePlace (e.place i), e.lowWords.contains⟩

def rendered (e : Emitter) (pc dst : Nat) (op : IntOp) (x y : Arg) (yes no : Nat) : Result String := do
  let stmt ← Instructions.emitOp e [] pc (.scalar dst (.integer op x y)) yes no .ordinary
  return C.Statement.renderLines [stmt]

structure Emission (e : Emitter) (pc dst : Nat) (op : IntOp) (x y : Arg) (yes no : Nat) where
  text : String
  issued : rendered e pc dst op x y yes no = .ok text
  certificate : Certificate (homes e) op x y dst (C.label yes) (C.label no) (Parser.parseFragment text)

def inspect? (e : Emitter) (pc dst : Nat) (op : IntOp) (x y : Arg) (yes no : Nat) :
    Option (Emission e pc dst op x y yes no) := do
  match got : rendered e pc dst op x y yes no with
  | .error _ => none
  | .ok text =>
    let c ← certify? (homes e) op x y dst (C.label yes) (C.label no) (Parser.parseFragment text)
    return ⟨text,got,c⟩

end Vive.Core.Native.ScalarC
