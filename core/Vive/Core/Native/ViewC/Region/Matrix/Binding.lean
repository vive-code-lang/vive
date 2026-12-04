-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Region.Binding
import Vive.C.Views.Region.Matrix.Parser
import Vive.Core.Reference.Ambient.Region.Matrix.Reader

/-!
Translate the parsed two-loop helper into its source recipe. The byte orders, slot roles, seed and expression come from the emitted C. The selected source must implement both loops with those operand roles.
-/

namespace Vive.Core.Native.ViewC.Region.Matrix

open Reference.Ambient.Region (Lane)
open Reference.Ambient.Region.Matrix (Map Code)
open C.Views.Region.Matrix (Kernel)

def lane (k : Kernel) : Lane :=
  let g := k.geometry
  ⟨0,C.Views.Region.layout k.p k.inputBig,g.offset,k.raw,k.sample,.row ⟨g.row,3,g.base,g.position⟩⟩

def recipe (k : Kernel) : Map :=
  let g := k.geometry
  let inner : Reference.Ambient.Region.Plan := {
    p := k.p,expression := k.expr,args := Map.inputs,lanes := [lane k],captured := [],seed := .bits (.lit k.seed),
    initial := .lit 0,limit := 3,counter := g.column,accumulator := k.sum,next := k.tmp,output := 4,typed := false,
    row := some g.row}
  ⟨inner,g.row,g.dest,k.word,C.Views.Region.layout k.p k.outputBig⟩

def validate (k : Kernel) (p : Checked) (q : CheckedProc) :=
  Reference.Ambient.Region.Matrix.certify (recipe k) p q

structure Selection (p : Checked) (key symbol : String) (u : C.TranslationUnit) where
  proc : CheckedProc
  selected : p.findProc? key = some proc
  entry : C.Views.Region.Matrix.Entry u symbol
  code : Code (recipe entry.kernel) p proc

def inspect (p : Checked) (key symbol : String) (u : C.TranslationUnit) : Result (Selection p key symbol u) := do
  match h : p.findProc? key with
  | some proc =>
    let some e := C.Views.Region.Matrix.locate u symbol | throw s!"{symbol}: unrecognized matrix helper"
    let some code := validate e.kernel p proc | throw s!"{key}: different source matrix"
    return ⟨proc,h,e,code⟩
  | none => throw s!"{key}: missing source procedure"

end Vive.Core.Native.ViewC.Region.Matrix
