-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Frame.Contract

/-! A call lending one exclusive child passes its backing owner,
    start and count ahead of the ordinary parameters. -/
namespace Vive.Compiler.Correspondence.Framed.ChildForward
open Core

def selected? (src : Frame.Source) (symbol : String) : Option Proc := do
  let p ← src.slice?
  let (name,_) ← (src.invocation symbol).toOption
  (p.worker? name).filter (·.childWindows.length == 1)

/-- Keep the authored name on the owner position. Source inputs and
    exits retain their names when the two coordinate slots intervene. -/
def signature (src : Frame.Source) (symbol : String) (sig : Source.Signature) : Source.Signature := Id.run do
  let some d := selected? src symbol | return sig
  let _::first::count::_ := d.args | return sig
  let pos := sig.entry.findIdx (fun f => f matches .slot _) + 1
  let coord (s : Slot) : Source.Field := .slot {name := s.name,type := some "word",live := true}
  return {sig with entry := sig.entry.take pos ++ coord first :: coord count :: sig.entry.drop pos}

end Vive.Compiler.Correspondence.Framed.ChildForward
