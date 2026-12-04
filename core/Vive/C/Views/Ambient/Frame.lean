-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Variables
import Vive.C.Floating.Ambient.Definitions

/-! View workers carry binary32 and binary64 as unsigned integer
    objects. Connect their physical slots to the typed cell
    representation used by the parsed C numerical handlers. -/
namespace Vive.C.Views.Ambient
open Floating.Ambient (Handler)
open Scalar (Store)

def variable_ (x : Scalar.Variable) : Variable :=
  ⟨x.name,⟨.word,x.pointer⟩,x.ty == .u32,none⟩

def parameters (a : Handler) := a.params.map variable_

def cells (a : Handler) (slots : Slots) : Store := fun i =>
  a.params[i]?.map fun v => {ty := v.ty, contents := (readWord slots i).map (fun x => (x.toNat : Int)), writable := true}

def values (a : Handler) (cells : Store) : Slots :=
  Array.ofFn (n := a.params.length) fun i => ((cells i).bind (·.contents)).map fun bits =>
    .word (convert (a.params[i.val].ty == .u32) bits.toNat.toUInt64)

end Vive.C.Views.Ambient
