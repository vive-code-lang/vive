-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Repeat.Syntax
import Vive.Compiler.Correspondence.Framed.Indexed.Approach
import Vive.Core.Reference.Library.BufferRepeat.Zeroed

/-! Associate each operand in a written repetition with its physical
    slot. Every reachable implementation of that position calls a
    selected worker with a verified initialization contract. -/
namespace Vive.Compiler.Correspondence.Framed.Repeat
open Core Reference FrameOccupancy.Composition

structure Places where
  first : Nat
  dest : Nat
  count : Nat
  seed : Nat

structure Resolved (w : Plan) (s : Frame.Script) (q : CheckedProc) (x : Places) : Prop where
  first : Capture.lookup s w.first = .ok x.first
  dest : Capture.operand s (w.scope.argument w.dest) = .ok (.reg x.dest)
  count : Capture.operand s (w.scope.argument w.count) = .ok (.reg x.count)
  seed : Capture.operand s (w.scope.argument w.seed) = .ok (.reg x.seed)
  inside : x.dest < q.decl.slots.length
  separate : x.dest ≠ x.count ∧ x.dest ≠ x.seed

private def places (w : Plan) (s : Frame.Script) (q : CheckedProc) : Result {x // Resolved w s q x} :=
  match h : Capture.lookup s w.first, d : Capture.operand s (w.scope.argument w.dest),
        c : Capture.operand s (w.scope.argument w.count), v : Capture.operand s (w.scope.argument w.seed) with
  | .ok key,.ok (.reg dst),.ok (.reg n),.ok (.reg seed) =>
    if fit : dst < q.decl.slots.length ∧ dst ≠ n ∧ dst ≠ seed then
      .ok ⟨⟨key,dst,n,seed⟩,h,d,c,v,fit.1,fit.2⟩
    else .error "invalid destination of buffer.repeat"
  | _,_,_,_ => .error "missing source operand of buffer.repeat"

def Places.args (a : Places) := [a.dest,a.count,a.seed]

abbrev Usable (g : Checked) (q : CheckedProc) (pc : Nat) (x : Places) (wordCopy : Bool) (rows : Rows) :=
  (state rows pc).size = q.decl.slots.length →
    let facts := factsAt g.records q.decl rows pc
    facts[x.count]!.fits .word ∧ facts[x.seed]!.present = some true ∧
      (wordCopy = true → facts[x.seed]!.fits .word)

structure Call (g : Checked) where
  worker : Library.Worker g Library.BufferRepeat.Selected
  yes : Nat
  no : Nat

structure Selected (q : CheckedProc) (pc : Nat) (x : Places) (call : Call g) : Prop where
  instruction : q.code[pc]? = some (.step (.call call.worker.name [] x.args []) call.yes call.no)
  usable : Usable g q pc x call.worker.cert.val (Indexed.states g q)

private def selected (q : CheckedProc) (x : Places) (sites : Indexed.Sites p q) (pc : Nat) :
    Result (PLift (∃ call : Call p.graph, Selected q pc x call)) := do
  let some (.step _ y n) := q.code[pc]? | throw "missing call for buffer.repeat"
  let some worker ← pure (Library.Worker.find? p.graph q pc Library.BufferRepeat.worker?) | throw "different buffer.repeat worker"
  if call : q.code[pc]? = some (.step (.call worker.name [] x.args []) y n) then
    if ok : Usable p.graph q pc x worker.cert.val sites.states then
      return ⟨⟨worker,y,n⟩,call,sites.flow ▸ ok⟩
    else throw "unavailable buffer.repeat operands"
  else throw "different buffer.repeat arguments"

def Valid (w : Plan) (p : Frame.Order.Program) (q : CheckedProc) :=
  ∃ x, Resolved w p.script q x ∧ ∀ pc, Frame.Order.Reached p q x.first pc →
    Indexed.Approach p q x.first (fun i => ∃ call : Call p.graph, Selected q i x call) pc

def check (w : Plan) (p : Frame.Order.Program) (q : CheckedProc) (sites : Indexed.Sites p q) : Result (PLift (Valid w p q)) := do
  let ⟨x,h⟩ ← places w p.script q
  let ok ← sites.each x.first _ (Indexed.approach p q sites x.first _ (selected q x sites) q.code.size)
  return ⟨x,h,ok.down⟩

def all (p : Frame.Order.Program) (q : CheckedProc) (sites : Thunk (Result (Indexed.Sites p q))) :
    (ws : List Plan) → Result (PLift (∀ w ∈ ws, Valid w p q))
  | [] => .ok ⟨by simp⟩
  | w::ws => do
    let one ← check w p q (← sites.get)
    let tail_ ← all p q sites ws
    return ⟨List.forall_mem_cons.mpr ⟨one.down,tail_.down⟩⟩

end Vive.Compiler.Correspondence.Framed.Repeat
