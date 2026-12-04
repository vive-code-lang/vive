-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Compaction.Product
import Vive.C.Compaction.Finish.Execution

/-! The source procedure and the private C function share a completion
threshold. The caller receives the ordered contents of the cursor in
the same buffer allocation, including when its live regions overlap
their destination during the transfer. -/
namespace ViveProofs.Renderer.Compaction.Finish
open Vive Core Core.Reference
open Compiler.Rendered.Compaction (Image)
open Core.Compaction.Finish (cost)
open Reference.Library.Compaction.Finish (args output exhausted)
variable (im : Image g l name) {c : Core.Compaction Value} {x : C.Compaction.Cursor Value}
  {s : C.Compaction.State Value}

theorem origin : g.findProc? name = some im.input.proc ∧
    l.render = .ok im.product.unit ∧ im.definition.text ∈ im.product.unit.definitions ∧
    C.Compaction.worker im.definition.text = some im.definition.worker ∧
    im.definition.worker.name = l.toModule.symbol name ∧
    im.definition.worker.params = im.plan.params ∧ im.definition.worker.locals = im.plan.locals ∧
    im.plan.type_ = l.layout.ctype im.input.elem ∧ im.plan.copy = (l.layout.hostBinding im.input.elem).isSome :=
  ⟨im.input.lookup,im.product.issued,im.definition.member,im.definition.parsed,im.definition.named,
    im.form.params,im.form.locals,im.element,im.copy⟩

def source (im : Image g l name) (c : Core.Compaction Value) (cap : Nat) (policy : RunPolicy) (mem : Memory) (n : Nat) :=
  Machine.exec g policy n (Machine.frame im.input.proc (args cap c)) [] mem

def native (im : Image g l name) (s : C.Compaction.State Value) (n : Nat) :=
  C.Compaction.Worker.exec im.definition.worker n im.definition.worker.entry s

theorem contract (held : s.cursor im.plan.cursor = some x) (matches_ : x.Models cap c) :
    ∃ t, t im.plan.output = some (.buffer x.compacted) ∧ C.Compaction.Finish.Framed im.plan s t ∧
      x.compacted.Models cap c.finish ∧ ∀ n,
        (source im c cap policy mem n = if cost c ≤ n then .ok (.returned true (output cap c.finish),mem) else exhausted) ∧
        (native im s n = if cost c ≤ n then some (true,t) else none) := by
  obtain ⟨t,ran,here,frame⟩ := im.form.physical matches_ held
  exact ⟨t,here,frame,matches_.compacted,fun n => ⟨im.input.body.exact c n,ran n⟩⟩

theorem completed_iff (held : s.cursor im.plan.cursor = some x) (matches_ : x.Models cap c) :
    source im c cap policy mem n = .ok (.returned true (output cap c.finish),mem) ↔
      ∃ t, native im s n = some (true,t) ∧ t im.plan.output = some (.buffer x.compacted) := by
  obtain ⟨t,here,_,_,budgets⟩ := contract im (policy := policy) (mem := mem) held matches_
  rw [(budgets n).1,(budgets n).2]
  by_cases enough : cost c ≤ n
  · simp only [if_pos enough,true_iff]
    exact ⟨t,rfl,here⟩
  · simp [enough,exhausted]

theorem output_cells (held : s.cursor im.plan.cursor = some x) (matches_ : x.Models cap c)
    (done : native im s n = some (ok,t)) :
    ok = true ∧ cost c ≤ n ∧ ∃ b, t im.plan.output = some (.buffer b) ∧
      b.base = x.storage.base ∧ b.cap = cap ∧ b.len = c.kept.size + c.unread.length ∧
      C.Compaction.Span b.data 0 (c.kept.toList ++ c.unread) ∧
      ∀ i, b.data i = if x.kept ≤ i ∧ i < b.len then x.storage.data (i+c.holes) else x.storage.data i := by
  obtain ⟨u,ran,here,_⟩ := im.form.physical matches_ held
  have answer := (ran n).symm.trans done
  split at answer <;> try contradiction
  cases answer
  have post := matches_.compacted
  refine ⟨rfl,by assumption,x.compacted,here,rfl,post.cap_eq,?_,?_,?_⟩
  · simpa [Core.Compaction.finish,Core.Compaction.contents] using post.size
  · simpa [Core.Compaction.finish,Core.Compaction.contents] using post.live
  · intro i
    have eq : x.gap = c.holes := by unfold C.Compaction.Cursor.gap; have := matches_.read_eq; omega
    simp only [C.Compaction.Cursor.compacted,eq]

end ViveProofs.Renderer.Compaction.Finish
