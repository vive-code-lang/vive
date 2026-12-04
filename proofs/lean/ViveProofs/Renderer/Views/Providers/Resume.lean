-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers.Request

/-! The host supplies the promised stages. Both machines continue
    at the same status edge with the original view descriptors,
    backing and caller stack. -/
namespace ViveProofs.Renderer.Views.Providers
open Vive Core Core.Reference Native.ViewC.Providers
open Core.Native.ScalarC.Hosted (Writes Supplies)
open C.Scalar.Foreign (Reply)
open Group (Current Stack Related)
variable {p : Checked} {root symbol : String} {u : C.TranslationUnit} {reg : Native.ScalarC.Hosted.Catalog} {im : Image reg p root symbol u}
variable {notes : Core.Typing.Notes} {policy : RunPolicy} {scope : Interleaving.Addresses}
  {m before : Memory} {f : Native.ViewC.Group.Member p u.definitions} {start s : Slots}
  {pc : Nat} {c : C.Views.Slots} {loc : String} {ks : List Machine.Continuation} {ls : List C.Views.Program.Saved}
variable (typed : Core.Typing.WellTyped p root notes)
variable (cur : Current im notes policy scope m f start pc s c loc)
  (stack : Stack im notes policy scope m f start ks ls) (bounds : Interleaving.Confined scope before m)

variable {q : CheckedProc} {xs : List Nat} {y z : Nat} (b : Binding reg u.declarations f loc q xs y z)
  (hit : f.proc.code[pc]? = some (.step (.call q.decl.name [] xs []) y z))

include typed cur hit in
theorem inputs : Frame b s :=
  cur.typed.arguments typed (Group.concrete im) hit SlotTransfer.prepare (by simpa using b.adapter.selected)

private theorem staged (given : Frame b s) :
    Native.ViewC.Group.Staged p b.adapter.proc.decl (SlotTransfer.actuals s xs) reply.ok (result b s reply) := by
  have lookup : p.procs.find? (·.decl.name == q.decl.name) = some b.adapter.proc := by simpa using b.adapter.selected
  have name : b.adapter.proc.decl.name = q.decl.name := by simpa using List.find?_some lookup
  refine ⟨_,name.symm ▸ b.adapter.selected,rfl,by rw [b.adapter.external]; rfl,given.arity, Native.ScalarC.Hosted.staged b.adapter.proc.decl.args.length reply,?_⟩
  exact Hosted.produced _ _ _

include typed cur hit stack bounds in
theorem resume (writes : Writes (profile b) reply) :
    Related im notes policy scope before (.next (Hosted.answered b.adapter f.proc y z s xs reply) ks m)
      (continuation b c m.regions ls reply) := by
  have args := inputs typed cur b hit
  obtain ⟨store,out,done⟩ := responded (ks := ls) b cur.storage args writes
  rw [done]
  have lookup : p.procs.find? (·.decl.name == q.decl.name) = some b.adapter.proc := by simpa using b.adapter.selected
  have promise : Typed.PromisedExit b.adapter.proc.decl (SlotTransfer.actuals s xs) reply.ok (result b s reply) := by
    simp [Typed.PromisedExit,Proc.withoutRefusal,b.adapter.external]
  have act := cur.typed.foreign typed (Group.dispatch im) (Group.concrete im) hit SlotTransfer.prepare lookup
    b.adapter.external promise (parameters b out)
  have hist := cur.history.native hit SlotTransfer.prepare lookup b.adapter.external (staged (reply := reply) b args)
  have edge : b.site.toInvocation.exit reply.ok ∈ (C.Views.Block.call b.site).targets := by
    cases reply.ok <;> simp [C.Views.Block.targets,C.Scalar.Invocation.exit]
  have next : Current im notes policy scope m f start (if reply.ok then y else z) (edits b s reply)
      (updated b c store) (b.site.toInvocation.exit reply.ok) :=
    ⟨cur.member,Group.carryExtent cur.gates b.found edge rfl,cur.received,by cases reply.ok <;> first | exact b.yes | exact b.no,
      act,hist,Loans.restore_of cur.pins (no_loan b) b.placed b.found edge,C.Views.Normalized.restore cur.normalized b.placed (C.Views.Normalized.wide (by simp [C.Views.Wide,C.Views.Provider.parameters])),
      restored b cur.storage out,(confined b c).trans cur.permits,cur.calledOrdinal b.found edge b.placed (.call hit _ _),cur.resume b.found edge b.placed⟩
  exact .next next stack bounds

end ViveProofs.Renderer.Views.Providers
