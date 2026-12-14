-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Compiler.Correspondence.Framed.Repeat.Syntax
import Vive.Compiler.Correspondence.Framed.Indexed.Approach
import Vive.Compiler.Correspondence.Framed.CallOperands
import Vive.Core.Reference.Library.BufferRepeat.Zeroed

/-! Associate each operand in a written repetition with its physical
    slot. Every reachable implementation of that position calls a
    selected worker with a verified initialization contract. -/
namespace Vive.Compiler.Correspondence.Framed.Repeat
open Core Reference FrameOccupancy.Composition
open CallOperands (agrees available)

structure Places where
  first : Nat
  dest : Nat
  count : Arg
  seed : Arg

structure Resolved (w : Plan) (s : Frame.Script) (q : CheckedProc) (x : Places) : Prop where
  first : Capture.lookup s w.first = .ok x.first
  dest : Capture.operand s (w.scope.argument w.dest) = .ok (.reg x.dest)
  count : Capture.operand s (w.scope.argument w.count) = .ok x.count
  seed : Capture.operand s (w.scope.argument w.seed) = .ok x.seed
  inside : x.dest < q.decl.slots.length

private def places (w : Plan) (s : Frame.Script) (q : CheckedProc) : Result {x // Resolved w s q x} :=
  match h : Capture.lookup s w.first, d : Capture.operand s (w.scope.argument w.dest),
        c : Capture.operand s (w.scope.argument w.count), v : Capture.operand s (w.scope.argument w.seed) with
  | .ok key,.ok (.reg dst),.ok n,.ok seed =>
    if fit : dst < q.decl.slots.length then
      .ok ⟨⟨key,dst,n,seed⟩,h,d,c,v,fit⟩
    else .error "invalid destination of buffer.repeat"
  | _,_,_,_ => .error "missing source operand of buffer.repeat"

structure Call (g : Checked) where
  worker : Library.Worker g Library.BufferRepeat.Selected
  count : Nat
  seed : Nat
  yes : Nat
  no : Nat

def Call.args (call : Call g) (x : Places) := [x.dest,call.count,call.seed]

abbrev Usable (q : CheckedProc) (pc : Nat) (call : Call g) (rows : Rows) :=
  (state rows pc).size = q.decl.slots.length →
    let facts := factsAt g.records q.decl rows pc
    facts[call.count]!.fits .word ∧ facts[call.seed]!.present = some true ∧
      (call.worker.cert.val = true → facts[call.seed]!.fits .word)

structure Selected (q : CheckedProc) (pc : Nat) (x : Places) (call : Call g) : Prop where
  instruction : q.code[pc]? = some (.step (.call call.worker.name [] (call.args x) []) call.yes call.no)
  separate : x.dest ≠ call.count ∧ x.dest ≠ call.seed
  count : agrees (available g q pc) call.count x.count
  seed : agrees (available g q pc) call.seed x.seed
  usable : Usable q pc call (Indexed.states g q)

private def selected (q : CheckedProc) (x : Places) (sites : Indexed.Sites p q) (pc : Nat) :
    Result (PLift (∃ call : Call p.graph, Selected q pc x call)) := do
  let some (.step (.call _ _ [_,count,seed] _) y n) := q.code[pc]? | throw "missing call for buffer.repeat"
  let some worker ← pure (Library.Worker.find? p.graph q pc Library.BufferRepeat.worker?) | throw "different buffer.repeat worker"
  let call : Call p.graph := ⟨worker,count,seed,y,n⟩
  let known := CallOperands.availableFrom p.graph q sites.pcs.homes.val pc
  if h : q.code[pc]? = some (.step (.call worker.name [] (call.args x) []) y n) ∧
      (x.dest ≠ count ∧ x.dest ≠ seed) ∧ agrees known count x.count ∧ agrees known seed x.seed then
    if ok : Usable q pc call sites.states then
      have same : known = available p.graph q pc := by simp only [known,available,sites.pcs.homes.property]
      return ⟨call,h.1,h.2.1,same ▸ h.2.2.1,same ▸ h.2.2.2,sites.flow ▸ ok⟩
    else throw "unavailable buffer.repeat operands"
  else throw "different buffer.repeat arguments"

def Valid (w : Plan) (p : Frame.Order.Program) (q : CheckedProc) :=
  ∃ x, Resolved w p.script q x ∧ ∀ pc, Frame.Order.Reached p q x.first pc →
    Indexed.Approach p q x.first (fun i => ∃ call : Call p.graph, Selected q i x call) pc

def check (w : Plan) (p : Frame.Order.Program) (q : CheckedProc) (sites : Indexed.Sites p q) : Result (PLift (Valid w p q)) := do
  let ⟨x,h⟩ ← places w p.script q
  let ok ← sites.each x.first _ (Indexed.approach p q sites x.first _ (selected q x sites) q.code.size)
  return ⟨x,h,ok.down⟩

def all (sites : Indexed.Sites p q) :
    (ws : List Plan) → Result (PLift (∀ w ∈ ws, Valid w p q)) :=
  Certification.all fun w => check w p q sites

end Vive.Compiler.Correspondence.Framed.Repeat
