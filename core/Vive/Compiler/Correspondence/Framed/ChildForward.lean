-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Frame.Contract

/-! One or two leading children share a single backing slot. The start
    and count of each child precede the ordinary inputs and results. -/
namespace Vive.Compiler.Correspondence.Framed.ChildForward
open Core

def selected? (src : Frame.Source) (symbol : String) : Option Proc := do
  let p ← src.slice?
  let (name,_) ← (src.invocation symbol).toOption
  (p.worker? name).filter (!·.childWindows.isEmpty)

structure Signature where
  frame : Source.Signature
  sibling? : Option String := none

instance : Coe Signature Source.Signature := ⟨Signature.frame⟩

abbrev Signature.formals (s : Signature) := s.frame.formals

def Signature.operand (s : Signature) (name : String) :=
  if s.sibling? == some name then s.formals.head!.name else name

/-- Keep the first child's name on the shared owner. A second child
    denotes the same slot with its own separately checked coordinates. -/
def signature (src : Frame.Source) (symbol : String) (sig : Source.Signature) : Signature := Id.run do
  let some d := selected? src symbol | return {frame := sig}
  let pos := sig.entry.findIdx (fun f => f matches .slot _) + 1
  let coord (s : Slot) : Source.Field := .slot {name := s.name,type := some "word",live := true}
  let coords := (d.args.drop 1).take (2*d.childWindows.length)
  let sibling? := if d.childWindows.length == 2 then sig.formals[1]?.map (·.name) else none
  let tail := (sig.entry.drop pos).filter fun
    | .slot f => sibling? != some f.name
    | _ => true
  return {frame := {sig with entry := sig.entry.take pos ++ coords.map coord ++ tail}, sibling?}

end Vive.Compiler.Correspondence.Framed.ChildForward
