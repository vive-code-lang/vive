-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Reader
import Vive.Compiler.Load
import Vive.Core.Declarations.Linked
import Vive.Core.Reference.FrameOccupancy.Execution

open Vive.Core Reference

private def source := "record Pair first:owner second:owner
private proc package in a:owner b:owner pair?:Pair ok pair err =
  pack pair a b
  return ok
end
proc compose in a:owner b:owner ok - err =
  locals p:Pair
  call package a b p ?
  drop p
  return ok
end"

/-- Even when a callee receives two well-shaped owners, a repeated
    actual would give it two copies of the same identity. -/
private def repeated : Bool := Id.run do
  let .ok graph := Vive.Compiler.fromSource source | return false
  let some q := graph.findProc? "compose" | return false
  let input := graph.declarations
  unless (FrameOccupancy.Composition.certify input graph "compose").isOk do return false
  let args : Slots := #[some (.owner 0 #[3]),some (.owner 1 #[4,5])]
  let m : Memory := {held := 3,owners := 2}
  let .ok (.returned true _,done) := Machine.exec graph {} 20 (Machine.frame q args) [] m | return false
  unless done.released == #[1,0] && done.held == 0 do return false
  let some (.step (.call name ts [a,_,p] []) y n) := (q.code[0]? : Option Instr) | return false
  let code := q.code.set! 0 (.step (.call name ts [a,a,p] []) y n)
  let edited := {q with graph := SSA.build q.decl code (SSA.signatures (graph.procs.map (·.decl)))}
  let procs := graph.procs.map fun f => if f.decl.name == "compose" then edited else f
  let altered := {graph with procs}
  let .ok (.returned true _,wrong) := Machine.exec altered {} 20 (Machine.frame edited args) [] m | return false
  return wrong.released == #[0,0] && !(FrameOccupancy.Composition.certify input altered "compose").isOk

#guard repeated

private def windows := "proc pick in first:ref<array<owner,2>> other:ref<array<owner,2>> result?:ref<owner>@first ok = result err =
  locals subset:slice<owner>
  slice.open subset first 1 1 ?
  slice.get result subset 0 ?
  return ok
end"

/-- Both arrays have the same type. The selected resident still has
    to come from the first argument after the temporary slice ends. -/
private def projected : Bool := Id.run do
  let .ok graph := Vive.Compiler.fromSource windows | return false
  let some q := graph.findProc? "pick" | return false
  let input := graph.declarations
  unless (FrameOccupancy.Composition.certify input graph "pick").isOk do return false
  let some (.step (.openSlice dst _ start count) y n) := (q.code[0]? : Option Instr) | return false
  let code := q.code.set! 0 (.step (.openSlice dst 1 start count) y n)
  let edited := {q with graph := SSA.build q.decl code {}}
  return !(FrameOccupancy.Composition.certify input {graph with procs := [edited]} "pick").isOk

#guard projected

private def wrapped := "record Point x:word
sealed variant Found anchored Point = Missing | Present field:ref<word>

private proc find_x in point:ref<Point> choice?:Found@point ok = choice err =
  locals x:ref<word>
  ref.local x point.x
  return choice Present x
end

proc extract in point:ref<Point> choice:Found@point x?:ref<word>@point ok point x err point
  match choice Missing -> absent | Present x -> present
present: return ok
absent: return err
end

proc recover in point:ref<Point> other:ref<Point> x?:ref<word>@point ok = x err =
  locals choice:Found@point
  call find_x point choice ?
  call extract point choice x ?
  return ok
end"

open FrameOccupancy.Composition in
/-- The returned reference crosses two calls inside an anchored variant.
    Check the operation against the original successor facts after swapping
    just the parent with another, identically typed input. -/
private def anchored : Bool := Id.run do
  let .ok p := Vive.Compiler.fromSource wrapped | return false
  let input := p.declarations
  let some q := p.findProc? "recover" | return false
  let .ok cert := certify input p "recover" | return false
  let point := fun x => some (Value.reference (.record [.word x]))
  let args := #[point 17,point 42,none]
  let .ok (.returned true slots,_) := Machine.exec p {} 32 (Machine.frame q args) [] {} | return false
  let some (.reference (.word 17)) := slots[2]! | return false
  let .ok rows := Check.flowStates input q.decl q.code p.withoutErr (CallFrame.infer p) | return false
  let check := checkAt p cert.names q.decl (factsAt p.records q.decl rows)
  for (ins,i) in q.code.toList.zipIdx do
    if let .step (.call "extract" ts [0,choice,x] []) y n := ins then
      return (check i ins).isOk && !(check i (.step (.call "extract" ts [1,choice,x] []) y n)).isOk
  return false

#guard anchored
