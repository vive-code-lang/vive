-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Core.Optimize.Constants
import Vive.Core.Optimize.EffectPlan
import Vive.Core.ScalarInputs.Forwarding
import Vive.Analysis.ForwardLoads.Flow

namespace Vive.Core.Optimizer

open Vive.Analysis

/-- A word cell survives only if its owner, index and saved value are
    unchanged. A possible write through an alias invalidates every cell. -/
private def cellEffects (p : CheckedProc) (slots : Array Slot) (inputs : InputPlan) (summary : EffectPlan) :=
  let cursor := Thunk.mk fun _ => summary.atProc p
  let frame : List Nat → ForwardLoads.Effect := fun
    | [] => .unchanged
    | [dst] => .write dst
    | writes => .frame writes
  let effect : Op → Bool → ForwardLoads.Effect := fun op ok =>
    match op with
    | .load d s i =>
      if !ok then .unchanged else if slots[s]!.ty == .owner then .load d s i else .write d
    | .store s i a =>
      if slots[s]!.ty != .owner then .unknown else if ok then .store s i a else .unchanged
    | .call name _ args _ =>
      let e := cursor.get.onOp op (if ok then .success else .refusal)
      if e.external then .unknown
      else if e.writes == 0 then
        frame ((inputs.writes name args).filter fun i => slots[i]!.ty.isScalar || e.descriptors.testBit i)
      -- With only scalars and exclusive owners, a payload write cannot
      -- reach an owner left in the caller. Forget every actual on this edge.
      else if args.all (fun i => slots[i]!.ty.isScalar || slots[i]!.ty == .owner) then frame args
      else .unknown
    | .bank _ | .move .. | .object (.write ..) | .byteStore .. | .copyFromSlice .. => .unknown
    | .set d _ | .countZeros _ d _ | .bin _ d .. | .clear d | .alloc d _ | .fromWords d _
    | .openSpan d .. | .openSlice d .. | .octetFind d .. | .reserve d _ | .shrinkTo d _
    | .protocol (.recvWord _ d) => if ok then .write d else .unchanged
    | .host h => if ok then frame h.destination.toList else .unchanged
    | .cmp .. | .boolEq .. | .choice | .joinStart | .protocol _ => .unchanged
    | _ => match ScalarInputs.written ok op with
      | some changed => frame changed
      | none => frame ((List.range slots.size).filter fun i => !SlotUse.disjoint i op)
  p.code.map fun ins => Instr.edges ins .unchanged effect

/-- A forwarded word comes from the closed cell table at the actual load.
    Other accesses keep both successors until the final worker is validated. -/
def simplifyAccesses (p : CheckedProc) (inputs : InputPlan) (summary : EffectPlan) : Result CheckedProc := do
  let slots := p.decl.slots.toArray
  let owned := fun i => (slots[i]?).any (·.ty == .owner)
  unless p.code.any (fun | .step (.load _ s _) .. => owned s | _ => false) do return ← prune p
  let forwards := (ForwardLoads.infer (cellEffects p slots inputs summary) id).getD #[]
  let mut code := p.code
  let mut changed := false
  for h : pc in [:p.code.size] do
    let .step (.load dst s i) yes _ := p.code[pc] | continue
    unless owned s do continue
    let available := fun (a : Arg) => match a with
      | .lit _ => true
      | .reg r => p.occupiedAt pc r && (slots[r]?).any (·.ty == .word)
    if let some v := (forwards[pc]?).join.bind (ForwardLoads.select · available s i) then
      code := code.set! pc (.step (.set dst v) yes yes)
      changed := true
  prune (if changed then p.withCode code (inputs.getD · []) else p)

end Vive.Core.Optimizer
