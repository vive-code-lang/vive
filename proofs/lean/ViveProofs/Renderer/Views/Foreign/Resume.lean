-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Foreign.Request

/-! Every service reply satisfying its write contract restores the
    parent's slots, pins and writable extent. Both the caller
    and its saved stack see the provider's resulting heap. -/
namespace ViveProofs.Renderer.Views.Foreign
open Vive Core Core.Reference Native.ViewC.Foreign
open Core.Native.ScalarC.Hosted (Writes ports produce)
open C.Views.Foreign (Input Output canonical)
open Group (Current Stack Related)
variable {p : Checked} {root symbol : String} {u : C.TranslationUnit} {reg : Catalog}
variable {rule : Native.ViewC.Group.ExternalRule p u.definitions} {im : Native.ViewC.Group.Image p root symbol u .entire rule}
variable {notes : Core.Typing.Notes} {policy : RunPolicy} {scope : Interleaving.Addresses}
  {m before : Memory} {f : Native.ViewC.Group.Member p u.definitions} {start s : Slots}
  {pc : Nat} {c : C.Views.Slots} {loc : String} {ks : List Machine.Continuation} {ls : List C.Views.Program.Saved}
variable (typed : Core.Typing.WellTyped p root notes)
variable (cur : Current im notes policy scope m f start pc s c loc)
  (stack : Stack im notes policy scope m f start ks ls) (bounds : Interleaving.Confined scope before m)

variable {q : CheckedProc} {xs : List Nat} {ws : List CallWindow} {y z : Nat}
  (b : Binding reg u.declarations f loc q xs ws y z)
  (site : f.proc.code[pc]? = some (.step (.call q.decl.name [] xs ws) y z))
  {parents : List (Nat × ByteView)} (opened : prepareCall s xs ws = .ok (some (passed b s,parents)))

open FrameOccupancy.Composition (Inputs)
variable {values : C.Views.Slots} {reply : Output}

include typed cur site opened in
theorem inputs : Inputs p.records q.decl (passed b s) :=
  cur.typed.arguments typed (Group.concrete im typed) site opened (by simpa using b.adapter.selected)

include typed cur stack bounds site opened in
theorem resume (vals : Storage b.adapter.handler.params.length m (passed b s) values)
    (access_ : Group.Within (footprint b.adapter.handler.params values) (footprint f.worker.vars c))
    (give : Writes (ports q.decl) reply.words)
    (limits : Interleaving.Confined (permitted (profile q.decl) (passed b s)) m (edited m reply)) :
    Related im notes policy scope before (.next (answered b s parents reply) ks (edited m reply))
      (continuation b values c ls reply) := by
  let args := C.Views.inherit values
  let output := b.adapter.handler.updated args reply.words
  have init := inputs typed cur b site opened
  have start_ : Storage b.adapter.handler.params.length m (passed b s) args := vals.inherit
  have use_ : Group.Within (footprint b.adapter.handler.params args) scope :=
    fun r i hit => cur.permits _ _ (access_ _ _ (inheritedFootprint hit))
  have edit := limits.weaken ((permissions b.adapter start_).trans use_)
  have lookup : p.procs.find? (·.decl.name == q.decl.name) = some q := by simpa using b.adapter.selected
  have promise : Typed.PromisedExit q.decl (passed b s) reply.words.ok (answer q (passed b s) reply.words) := by
    simp [Typed.PromisedExit,Proc.withoutRefusal,b.adapter.external]
  have act := cur.typed.foreign typed (Group.dispatch im typed) (Group.concrete im typed) site opened lookup
    b.adapter.external promise (parameters b.adapter init give)
  have hist := cur.history.native site opened lookup b.adapter.external (staged (r := reply.words) b init.arity)
  have child : Storage b.adapter.endpoint.vars.length (edited m reply) (answer q (passed b s) reply.words) output := by
    simpa [Native.ViewC.Group.Endpoint.vars,Adapter.endpoint] using updated (r := reply.words) b.adapter (start_.after edit)
  have childCaps : Group.Within (footprint b.adapter.endpoint.vars output) scope := by
    simpa [Native.ViewC.Group.Endpoint.vars,Adapter.endpoint] using (permissions_after (r := reply.words) start_.size).trans use_
  obtain ⟨st,area⟩ := Group.regain b.plan opened (retains b init.arity) (cur.storage.after edit)
    ⟨child.covers,child.physical,fun live _ => child.has live⟩ cur.permits childCaps
  have count : b.plan.routes.length = b.adapter.handler.params.length := b.plan.binds.1.symm.trans (Group.size b.plan)
  have remote : ∀ i k v, i < b.plan.routes.length → output[i]! ≠ some (.loan (some k) v) :=
    fun i k v h => no_local start_.size i k v (count ▸ h)
  have edge : b.site.toInvocation.exit reply.words.ok ∈ (C.Views.Block.call b.site).targets := by
    cases reply.words.ok <;> simp [C.Views.Block.targets,C.Scalar.Invocation.exit]
  let parent : Current im notes policy scope (edited m reply) f start (if reply.words.ok then y else z)
      (Group.restored s xs parents (answer q (passed b s) reply.words))
      (C.Views.Call.restore c output b.plan.routes) (b.site.toInvocation.exit reply.words.ok) :=
    ⟨cur.member,Group.carryExtent cur.gates b.found edge rfl,cur.received,by cases reply.words.ok <;> first | exact b.plan.yes | exact b.plan.no,
      act,hist,Loans.restore_of cur.pins remote b.plan.placed b.found edge,C.Views.Normalized.restore cur.normalized b.plan.placed (C.Views.Normalized.wide b.adapter.wide),
      st,area,cur.calledOrdinal b.found edge b.plan.placed (.call site _ _),cur.resume b.found edge b.plan.placed⟩
  simp only [continuation,C.Views.Foreign.continueWith,valid b.adapter give,if_true]
  exact .next parent (stack.after edit) (bounds.trans edit)

end ViveProofs.Renderer.Views.Foreign
