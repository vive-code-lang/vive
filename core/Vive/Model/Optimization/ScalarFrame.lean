import Vive.Model.Optimization.Scratch

namespace Vive.Model.Optimization.ScalarFrame

open Vive.Analysis

open Language

abbrev Statement := Instr Standard.Op Standard.Cut

/-- These native operations pass the address of a word, or the frame itself,
to a runtime helper. No address is passed for a statically empty restore or
for a fork lowered to an immediate return or an ordinary call. -/
private def exposes (id : Nat) (scratch : SavedSlots.Plan) (entryReturns : Array (Option Bool)) :
    Statement → Bool
  | .prim (.inl (.system (.restore _ slot))) .. => scratch.mayHold id slot
  | .prim (.inl (.recvWord ..)) .. => true
  | .fork _ l r .. => entryReturns[l]!.isNone && entryReturns[r]!.isNone
  | _ => false

/-- Select procedures where a frame address reaches a runtime helper, possibly
through callees or recursion. For the others Clang sees every use without
introducing separate locals. The input is the code that survived folding. -/
def analyze (code : List Reach.Procedure) (scratch : SavedSlots.Plan) (entryReturns : Array (Option Bool)) :
    _root_.Std.HashSet Nat := Id.run do
  let mut callers : _root_.Std.HashMap Nat (List Nat) := {}
  let mut marked : _root_.Std.HashSet Nat := {}
  for p in code do
    for stmt in p.code do
      let some stmt := stmt | continue
      if exposes p.id scratch entryReturns stmt then marked := marked.insert p.id
      for callee in Reach.callees stmt do
        callers := callers.alter callee fun prev => p.id :: prev.getD []
  let mut pending := marked.toList
  -- A procedure enters the worklist only when it is first marked.
  for _ in [:code.length] do
    let next :: rest := pending | break
    pending := rest
    for caller in callers.getD next [] do
      unless marked.contains caller do
        marked := marked.insert caller
        pending := caller :: pending
  return marked

end Vive.Model.Optimization.ScalarFrame
