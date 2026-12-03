-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Native.Prepare
import Vive.Core.Native.ScalarC.Emission

open Vive.Core Native
open Vive.C.Scalar

private def addr : Address
  | .deref (.name "a0") => 0
  | .deref (.name "a1") => 1
  | .deref (.name "a2") => 2
  | _ => 3

private def exercise (text : String) (t : CType) (x y : Int) (dst : Nat) (expected : Int) : IO Unit := do
  let store : Store := fun i => ([some x,some y,none][i]?).map fun v => ⟨t,v,true⟩
  let some exit := execText text addr store | throw (IO.userError "undefined C execution")
  unless (exit.store dst).bind Cell.contents == some expected do
    throw (IO.userError s!"unexpected store after {text}")

def main : IO Unit := do
  let graph ← Vive.Compiler.load "tests/integration/integers/kernels.vive"
  let mut sites := 0
  for q in graph.procs do
    let l ← IO.ofExcept (Lowering.prepare graph q.decl.name "" false)
    for frame in l.workerFrames do
      let e := l.emitter frame
      if e.proc.decl.name != q.decl.name then continue
      for (i,pc) in ← IO.ofExcept e.proc.reachable do
        let .step (.scalar dst (.integer op x y)) yes no := i | continue
        if !op.fn.checked then continue
        let some c := ScalarC.inspect? e pc dst op x y yes no
          | throw (IO.userError s!"failed to validate {q.decl.name}:{pc}")
        sites := sites + 1
        if q.decl.name == "same_on_overflow" then
          exercise c.text (.fixed op.src) 125 2 0 127
          exercise c.text (.fixed op.src) 125 3 0 125
        if q.decl.name == "remainder" then
          exercise c.text .i64 (-2^63) (-1) 2 0
        if q.decl.name == "quotient" then
          let wrong := c.text.replace "&&" "||"
          let some parsed := Parser.parseFragment wrong | throw (IO.userError "expected a valid C fragment")
          if (ScalarC.certify? (ScalarC.homes e) op x y dst (Vive.C.label yes) (Vive.C.label no) (some parsed)).isSome then
            throw (IO.userError "validated an incorrect refusal condition")
  IO.println s!"Validated {sites} rendered checked integer statements."
