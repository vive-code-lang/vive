-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Constants
import Vive.Analysis.CursorBounds
import Vive.Analysis.ForwardLoads

namespace Vive.Core.Optimizer

open Vive.Analysis

private def demand : Instr → Cursor.Demand
  | .step (.cmp _ a b) .. => .compare a b
  | .step op .. =>
    match Access.ofOp op with
    | some a => .access a.owner a.index (op matches .store .. | .byteStore ..)
    | none => .other
  | _ => .other

def accessBounds (p : CheckedProc) (graph : Bounds.Graph) : Array Bool := Id.run do
  let sites := p.code.map Access.atInstr
  if !sites.any Option.isSome then return #[]
  let table := (Bounds.solve graph []).getD #[]
  let base := sites.mapIdx fun pc site => site.any fun a =>
    (table[pc]?).join.any (Bounds.proves · a.owner a.index (a.width-1))
  let some domain := Cursor.domain (p.code.map demand) base | return base
  let some cursors := Cursor.solve domain.val graph | return base
  return sites.mapIdx fun pc site => base[pc]! || site.any fun a => a.width == 1 &&
    (cursors[pc]?).join.any fun f => domain.val.read f (.word a.index) (.size a.owner) == .strict

/-- Specialize edges only when the access has no other refusal condition.
    Value-width checks on byte stores survive a proved address. -/
def simplifyAccesses (p : CheckedProc) (inputs : InputPlan) : Result (CheckedProc × Array Bool) := do
  if !p.code.any (fun i => (Access.atInstr i).isSome) then return (← prune p,#[])
  let bounds := accessBounds p (effects p inputs .extent)
  let slots := p.decl.slots.toArray
  let owned := fun i => (slots[i]?).any (·.ty == .owner)
  let forwards := if p.code.any (fun | .step (.load _ s _) .. => owned s | _ => false)
    then (ForwardLoads.solve (effects p inputs .cells)).getD #[] else #[]
  let code := p.code.mapIdx fun pc ins => Id.run do
    let .step op yes no := ins | return ins
    if let .load dst s i := op then
      if owned s then
        let available := fun (a : Arg) => match a with
          | .lit _ => true
          | .reg r => (p.occupied[pc]?.getD 0).testBit r && (slots[r]?).any (·.ty == .word)
        if let some v := (forwards[pc]?).join.bind (ForwardLoads.select · available s i) then
          return .step (.set dst v) yes yes
    if bounds[pc]?.getD false && (op matches .host (.get ..) | .load .. | .store .. | .byteLoad .. | .octetLoad ..) then
      return .step op yes yes
    return .step op yes no
  return (← prune {p with code},bounds)

end Vive.Core.Optimizer
