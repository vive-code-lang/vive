-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Build
import Vive.Core.Optimize.Prune
import Vive.Core.Optimize.EffectPlan
import Vive.Core.Optimize.Elision.Flow
import Vive.Core.DeferredIndex
import Vive.Core.ScalarInputs.Forwarding
import Vive.Analysis.ForwardLoads.Flow

namespace Vive.Core.Optimizer

open Vive.Analysis

/-- A word cell survives only if its owner, index and saved value are
    unchanged. A possible write through an alias invalidates every cell. -/
private def cellEffects (p : CheckedProc) (slots : Array Slot) (inputs : InputPlan) (summary : EffectPlan) :=
  let cursor := deferredIndex fun _ => summary.atProc p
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
    | .bank _ | .object (.write ..) | .byteStore .. | .fillRange .. | .copyFromSlice .. => .unknown
    | .set d _ | .countZeros _ d _ | .bin _ d .. | .clear d | .alloc d _ | .fromWords d _
    | .openSpan d .. | .openSlice d .. | .octetFind d .. | .reserve d _ | .shrinkTo d _
    | .protocol (.recvWord _ d) => if ok then .write d else .unchanged
    | .host h => if ok then frame h.destination.toList else .unchanged
    | .cmp .. | .boolEq .. | .choice | .joinStart | .protocol _ => .unchanged
    | _ => (ScalarInputs.clobbers ok op).elim .unknown frame
  p.code.map fun ins => Instr.edges ins .unchanged effect

/-- A declared grant already precludes host admission. Otherwise a local
    word bound can make a protocol unreachable. Treat callees as opaque
    and leave native guard selection to the final worker. -/
private def protocolBounds (p : CheckedProc) (users : Std.HashSet String) : Elision.Sites p .opaque := Id.run do
  unless !users.isEmpty && users.contains p.decl.name && !p.decl.capabilities.used do return {}
  let mut pcs := #[]
  for h : pc in [:p.code.size] do
    let .step op yes no := p.code[pc] | continue
    if yes != no && (op matches .load .. | .store ..) then pcs := pcs.push pc
  return Elision.selectSites p .opaque {} {} pcs

def simplifyAccesses (p : CheckedProc) (inputs : InputPlan) (summary : EffectPlan) : Result CheckedProc := do
  let users ← summary.protocolUsers
  let slots := p.decl.indexedSlots
  let owned := fun i => (slots.get[i]?).any (·.ty == .owner)
  let reads := p.code.any (fun | .step (.load _ s _) .. => owned s | _ => false)
  let proven := (protocolBounds p users).pcs
  unless reads || !proven.isEmpty do return ← prune p
  let forwards := if reads then (ForwardLoads.infer (cellEffects p slots.get inputs summary) id).getD #[] else #[]
  let mut code := p.code
  let mut changed := false
  for h : pc in [:p.code.size] do
    let .step op yes _ := p.code[pc] | continue
    let forwarded : Option Op := do
      let .load dst s i := op | none
      guard (owned s)
      let available := IR.Arg.onRegister fun r =>
        p.occupiedAt pc r && (slots.get[r]?).any (·.ty == .word)
      let v ← (forwards[pc]?).join.bind (ForwardLoads.select · available s i)
      return .set dst v
    if forwarded.isSome || (!proven.isEmpty && proven.contains pc) then
      code := code.set! pc (.step (forwarded.getD op) yes yes)
      changed := true
  if changed then return p.withCode (← pruneCode code) (inputs.getD · [])
  prune p

end Vive.Core.Optimizer
