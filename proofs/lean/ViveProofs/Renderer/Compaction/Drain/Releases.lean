-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Compaction.Drain.Methods
import ViveProofs.ABI.Resources.Invocations

/-! Replay the destruction events returned by the emitted close worker.
Each event selects its actual helper symbol. The header and recursive
destructor plan determine the resulting physical allocation ledger. -/
namespace ViveProofs.Renderer.Compaction.Drain
open Vive
open C.Resources
open C.Mapped.Owners (Ledger)
open C.Compaction (Effect)
open C.Compaction.Drain (destroyed resident)
open Core.Reference (Value)
open Compiler.Rendered.Compaction.Drain (Image)
open ABI.Resources (Represents applied)
open ABI.Resources.Invocations
open ABI.Mapped.Owners (Paired)

def backing (b : C.Compaction.Buffer Payload) (xs : List Payload) : Payload :=
  .storage ⟨if b.base = 0 then none else some b.base,b.cap,b.len,.buffer⟩ (.ofList xs)

private theorem collected (h : C.Compaction.Span cells start xs) :
    (List.range' start xs.length).mapM cells = some xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.range'_succ,List.mapM_cons,h.1,ih h.2]
    rfl

def applyEvent (ty : String) (decls : List String) (header : String) (observe : Bool)
    (before : Ledger) : Effect Payload → Option Ledger
  | .destroy name v => (Callee.link ⟨ty,some name⟩ decls header observe v before).map Prod.snd
  | .destroyBuffer name b => do
    let xs ← (List.range' 0 b.len).mapM b.data
    (Callee.link ⟨"vv_buffer",some name⟩ decls header observe (backing b xs) before).map Prod.snd
  | .release _ => none

def replay (ty : String) (decls : List String) (header : String) (observe : Bool)
    (events : List (Effect Payload)) (before : Ledger) :=
  events.foldlM (applyEvent ty decls header observe) before

private theorem inert (rt : C.Mapped.Owners.Runtime.Checked observe header) (storage : Header.Checked header)
    (v : Payload) (l : Ledger) : Callee.link ⟨ty,none⟩ ds header observe v l = some (v,l) := by
  simp [Callee.link,rt.read,storage.parsed,Callee.invoke,Callee.plan,Plan.execute,Plan.follow,Trace.replay]

theorem calls (c : Callee) (rt : C.Mapped.Owners.Runtime.Checked observe header) (storage : Header.Checked header)
    (xs : List Payload) (l : Ledger) :
    replay c.cType ds header observe (destroyed c.symbol xs) l = consume (Callee.link c ds header observe) xs l := by
  obtain ⟨ty,fn⟩ := c
  cases fn with
  | some name =>
    rw [C.Compaction.Drain.destroyed_named]
    simp [replay,consume,List.foldlM_map,applyEvent]
  | none =>
    rw [C.Compaction.Drain.destroyed_inert]
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [consume,inert rt storage] using ih

/-- A physical typed payload corresponds to each logical unread item.
The named calls from the actual worker produce exactly the ownership
effects of its Core execution, including observed bank receipts. -/
theorem settled (im : Image g lower name) (kind : im.input.kind = .close)
    (rt : C.Mapped.Owners.Runtime.Checked observe header) (storage : Header.Checked header)
    (r : Core.Reference.Library.VectorInto.Request) {c : C.Compaction.Cursor Payload}
    (model : c.Models r.cap logical) (input : s resident = some (.cursor c))
    (items : List (Payload × Value)) (cells : items.map Prod.fst = logical.unread)
    (source : items.map Prod.snd = r.value.unread)
    (rep : ∀ x ∈ items,Represents (im.implements kind).release.shape x.1 x.2)
    (prior : Paired before r.mem) :
    let n := 12+7*items.length
    let fn := (im.implements kind).release.callee
    let call := Core.Reference.Library.VectorDrain.close r
    let effects := destroyed fn.symbol logical.unread
    let after := applied before (ordered items)
    call.runs g im.input.proc n ∧
      C.Compaction.Drain.Publishes im.worker im.lookup im.worker.entry s c.finish n effects ∧
      c.finish.Models r.cap logical.kept ∧
      replay fn.cType im.product.unit.declarations header observe effects before = some after ∧ Paired after call.final := by
  intro n fn call effects after
  have a : items.length = r.value.unread.length := by rw [← source,List.length_map]
  have b : items.length = logical.unread.length := by rw [← cells,List.length_map]
  have effect := (im.implements kind).release.effect
  obtain ⟨done_,paired⟩ := batch (callee rt storage effect) items prior rep
  refine ⟨?_,?_,survivors model,?_,?_⟩
  · rw [show n = 12+7*r.value.unread.length by unfold n; rw [a]]
    exact (im.body kind).executes r
  · rw [show n = 12+7*logical.unread.length by unfold n; rw [b]]
    exact (im.implements kind).body.complete model input
  · unfold effects
    rw [calls fn rt storage,←cells]
    exact done_
  · rw [source] at paired
    exact paired

/-- The final vector helper visits the surviving owners and frees the
backing after all unread items have been settled. -/
theorem discarded (im : Image g lower name) (kind : im.input.kind = .discard)
    (rt : C.Mapped.Owners.Runtime.Checked observe header) (storage : Header.Checked header)
    (r : Core.Reference.Library.VectorInto.Request) {c : C.Compaction.Cursor Payload}
    (model : c.Models r.cap logical) (input : s resident = some (.cursor c))
    (items : List (Payload × Value)) (cells : items.map Prod.fst = logical.unread)
    (source : items.map Prod.snd = r.value.unread)
    (rep : ∀ x ∈ items,Represents (im.implements kind).release.shape x.1 x.2)
    (kept : Represents (im.implements kind).backing.shape (backing c.finish logical.kept.toList) (.buffer r.cap r.value.kept))
    (prior : Paired before r.mem) :
    let f := im.implements kind
    let n := 15+7*items.length
    let call := Core.Reference.Library.VectorDrain.discardAll r
    let effects := destroyed f.release.callee.symbol logical.unread ++ [.destroyBuffer f.symbol c.finish]
    let after := applied (applied before (ordered items)) (backing c.finish logical.kept.toList).trace
    call.runs g im.input.proc n ∧
      (∃ post, im.worker.Completes im.lookup im.worker.entry s ⟨true,post,n,effects⟩) ∧
      replay f.release.callee.cType im.product.unit.declarations header observe effects before = some after ∧
      Paired after call.final := by
  intro f n call effects after
  have a : items.length = r.value.unread.length := by rw [←source,List.length_map]
  have b : items.length = logical.unread.length := by rw [←cells,List.length_map]
  obtain ⟨done_,paired⟩ := batch (callee rt storage f.release.effect) items prior rep
  rw [source] at paired
  obtain ⟨released,ledger⟩ := callee rt storage f.backing.effect _ _ _ _ kept paired
  refine ⟨?_,?_,?_,ledger⟩
  · rw [show n = 15+7*r.value.unread.length by unfold n; rw [a]]
    exact (im.body kind).executes r
  · rw [show n = 15+7*logical.unread.length by unfold n; rw [b]]
    exact f.body.complete model input
  · let fn := f.release.callee
    have closed : replay fn.cType im.product.unit.declarations header observe
        (destroyed fn.symbol logical.unread) before = some (applied before (ordered items)) := by
      rw [calls fn rt storage,←cells]
      exact done_
    have ptr : f.backing.callee.cType = "vv_buffer" := f.backing.name
    have target : f.backing.callee = ⟨"vv_buffer",some f.symbol⟩ := by rw [←ptr,←f.named]
    have ok := survivors model
    have data : (List.range' 0 c.finish.len).mapM c.finish.data = some logical.kept.toList := by
      rw [ok.size]; exact collected ok.live
    unfold effects replay
    rw [List.foldlM_append]
    change (replay _ _ _ _ _ _).bind _ = _
    rw [closed]
    simp only [List.foldlM_cons,List.foldlM_nil,applyEvent,data,bind,Option.bind,←target,released]
    rfl

end ViveProofs.Renderer.Compaction.Drain
