-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Compaction.Into.Product
import Vive.C.Compaction.Into.Endpoints
import Vive.C.Compaction.Into.Recovery
import Vive.C.Compaction.Into.Release
import Vive.C.Compaction.Header.Execution

/-! Match each selected consuming-iterator operation to its complete
C function in the actual emitted product. The C state retains the
allocation and the typed parameter pointees. Its resource events
identify the backing released by the runtime. -/
namespace ViveProofs.Renderer.Compaction.Into
open Vive Core Core.Reference Reference.Library
open Compiler.Rendered.Compaction.Into (Image)
open C.Compaction.Into
open Core.Compaction.Finish (cost)
variable (im : Image g l name) {b : C.Compaction.Buffer Value} {c : C.Compaction.Cursor Value}
  {s : C.Compaction.State Value} {layout : C.Compaction.Layout}

theorem origin :
    g.findProc? name = some im.input.proc ∧ l.render = .ok im.product.unit ∧
    im.definition.val.text ∈ im.product.unit.definitions ∧
    C.Compaction.worker im.definition.val.text = some im.worker ∧
    im.worker.name = l.toModule.symbol name ∧ im.lookup (l.toModule.symbol name) = some im.worker ∧
    Declarations im.product.unit.declarations (im.input.types.native l) (im.input.kind.native im.input.types l) ∧
    Form im.worker (im.input.types.native l) (im.input.kind.native im.input.types l) :=
  ⟨im.input.found,im.product.issued,im.definition.val.member,im.definition.val.parsed,im.definition.val.named,
    im.definition.property,im.declarations,im.form⟩

theorem begin_ (method : im.input.kind = .begin_) (r : VectorInto.Start) (model : b.Models r.cap r.value)
    (arg : s src = some (.buffer b)) :
    (VectorInto.begin_ r).runs g im.input.proc 3 ∧
    im.worker.Completes im.lookup im.worker.entry s ⟨true,started s b,3,[]⟩ ∧
    started s b initial = some (.cursor (b.openAt 0)) ∧
    (b.openAt 0).Models r.cap (.start r.value) :=
  ⟨(im.body method).down.executes r,(im.implements method).start arg,
    C.Compaction.State.here _,by simpa using model.openAt (Nat.zero_le _)⟩

theorem projected (model : c.Models cap logical) (taken : VectorInto.pop back logical = some (x,next)) :
    c.read < c.storage.len ∧ c.storage.data (positionAt c back) = some x ∧
      (advanced c back).Models cap next := by
  cases back
  · exact model.next taken
  · exact model.nextBack taken

theorem take (method : im.input.kind = .query (.pop back)) (r : VectorInto.Request)
    (model : c.Models r.cap r.value) (fit : layout.Fits r.cap) (arg : s resident = some (.cursor c))
    (taken : VectorInto.pop back r.value = some (item,next)) :
    let call := (VectorInto.Query.pop back).call r
    let moved := advanced c back
    call.runs g im.input.proc 4 ∧ call.ok = true ∧ call.out = VectorInto.pair r.cap next (some item) ∧
    im.worker.Completes im.lookup im.worker.entry s ⟨true,delivered im.worker.locals.isEmpty s moved (.item item),4,[]⟩ ∧
    layout.Access r.cap (positionAt c back) ∧ c.storage.data (positionAt c back) = some item ∧
    moved.storage.base = c.storage.base ∧ moved.storage.data = c.storage.data ∧ moved.Models r.cap next := by
  obtain ⟨valid,cell,remain⟩ := projected model taken
  have range : layout.Access r.cap (positionAt c back) := by
    have := model.order
    apply fit.access
    unfold positionAt; split <;> omega
  refine ⟨(im.body method).down.executes r,?_,?_,(im.implements method).take arg valid model.room cell,
    range,cell,?_,?_,remain⟩
  · simp [VectorInto.Query.call,VectorInto.visit,taken]
  · simp [VectorInto.Query.call,VectorInto.visit,taken]
  · cases back <;> rfl
  · cases back <;> rfl

theorem empty (logical : Core.Compaction α) (none_ : VectorInto.pop back logical = none) :
    logical.unread = [] := by
  obtain ⟨k,h,xs,rfl⟩ := logical.as_mk
  cases back
  · cases xs <;> first | rfl | simp [VectorInto.pop] at none_
  · cases last : xs.getLast? with
    | none => simpa using List.getLast?_eq_none_iff.mp last
    | some x =>
      obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp last
      simp [VectorInto.pop,Core.Compaction.nextBack_append] at none_

theorem exhausted (method : im.input.kind = .query (.pop back)) (r : VectorInto.Request)
    (model : c.Models r.cap r.value) (arg : s resident = some (.cursor c)) (done : VectorInto.pop back r.value = none) :
    let call := (VectorInto.Query.pop back).call r
    call.runs g im.input.proc 4 ∧ call.ok = false ∧ call.out = call.args ∧
    im.worker.Completes im.lookup im.worker.entry s ⟨false,returned im.worker.locals.isEmpty s c,4,[]⟩ ∧
    ∀ loc, loc ≠ tmp → returned im.worker.locals.isEmpty s c loc = s loc := by
  have eq : c.read = c.storage.len := by simpa [empty _ done] using model.len_eq.symm
  refine ⟨(im.body method).down.executes r,?_,?_,(im.implements method).exhausted arg eq,fun _ => returned_places _ arg⟩ <;>
    simp [VectorInto.Query.call,VectorInto.visit,done]

theorem length (method : im.input.kind = .query .length) (r : VectorInto.Request)
    (model : c.Models r.cap r.value) (arg : s resident = some (.cursor c)) :
    let n := r.value.pending.size.toUInt64
    (VectorInto.Query.length.call r).runs g im.input.proc 4 ∧
    im.worker.Completes im.lookup im.worker.entry s ⟨true,(referenced s).write dst (.word n),4,[]⟩ := by
  have eq : c.count = r.value.pending.size := model.unread
  exact ⟨(im.body method).down.executes r,by rw [←eq]; exact (im.implements method).length arg⟩

theorem slice (method : im.input.kind = .view) (x : VectorInto.Sized)
    (model : c.Models x.val.cap x.val.value) (fit : layout.Fits x.val.cap) (arg : s resident = some (.cursor c)) :
    let items := x.val.value.unread
    (VectorInto.slice x).runs g im.input.proc 5 ∧
    im.worker.Completes im.lookup im.worker.entry s ⟨true,borrowed s c,5,[]⟩ ∧
    (full c).len = items.length ∧ ((full c).first = none ↔ items = []) ∧
    ∀ i v, items[i]? = some v → (full c).first = some ⟨c.storage,c.read⟩ ∧
      c.storage.data (c.read+i) = some v ∧ layout.Access x.val.cap (c.read+i) := by
  have fit_ : c.count < 2^64 := by rw [C.Compaction.Cursor.count,model.unread]; exact x.property
  exact ⟨(im.body method).down.executes x,(im.implements method).view arg fit_ model.order.2.1,view_window model fit⟩

theorem remaining (method : im.input.kind = .recover fn) (r : VectorInto.Request)
    (model : c.Models r.cap r.value) (arg : s resident = some (.cursor c)) :
    let steps := cost r.value + 3
    (VectorInto.remaining r).runs g im.input.proc steps ∧
    ∃ post, im.worker.Completes im.lookup im.worker.entry s ⟨true,post,steps,[]⟩ ∧
      post dst = some (.buffer c.compacted) ∧ c.compacted.Models r.cap r.value.finish ∧
      c.compacted.base = c.storage.base ∧ ∀ i, i ≠ tmp → i ≠ dst → post i = s i := by
  let child := im.callee method
  obtain ⟨t,ran,output,frame⟩ := (im.implements method).recover child.found.property child.form arg model
  exact ⟨(im.body method).val.counted r,t,ran,output,model.compacted,rfl,frame⟩

theorem release (method : im.input.kind = .release) (x : VectorInto.Consuming)
    (model : c.Models x.val.cap x.val.value) (arg : s resident = some (.cursor c)) :
    let call := VectorInto.release x
    let out := dispose s c
    call.runs g im.input.proc out.steps ∧ im.worker.Completes im.lookup im.worker.entry s out ∧
    call.ok = out.ok ∧
    (if x.val.value.pending.size = 0 then
      out.freed = [⟨c.storage.base,x.val.cap⟩] ∧ call.final.held = x.val.mem.held - x.val.cap ∧
      out.state backing = some (.buffer .empty)
    else out.freed = [] ∧ call.out = call.args ∧ call.final = x.val.mem ∧ out.state resident = s resident) := by
  have no : c.kept = 0 := by simp [model.kept_eq,x.property.1]
  have count_ : c.count = x.val.value.pending.size := model.unread
  have steps : (dispose s c).steps = VectorInto.releaseSteps x := by
    simp only [VectorInto.releaseSteps,dispose,count_]; split <;> rfl
  dsimp only
  refine ⟨?_,(im.implements method).release arg model.order.2.1 no (count_.symm ▸ x.property.2),?_⟩
  · rw [steps]; exact (im.body method).down.counted x
  · by_cases h : x.val.value.pending.size = 0 <;>
      simp only [VectorInto.release,dispose,count_,h,↓reduceIte] <;>
      simp [released,retained,receipt,model.cap_eq,arg,C.Compaction.Exit.freed]

/-- The runtime functions in the supplied C header implement the
same measure, full borrowed descriptor and reclaimed allocation. -/
theorem helpers (rt : C.Compaction.Header.Checked header) (model : c.Models cap logical) (fit : layout.Fits cap) :
    (C.Compaction.Header.read header).map (fun lib => lib.count.eval layout c) = some logical.pending.size ∧
    (C.Compaction.Header.read header).bind (fun lib => lib.eval layout c 0 c.count) =
      some (C.Compaction.Header.publish layout (full c)) ∧
    (C.Resources.Header.read header).bind (fun lib => lib.link (C.Compaction.Header.descriptor c.close)) =
      some (C.Compaction.Header.descriptor (C.Compaction.Buffer.empty : C.Compaction.Buffer Value),
        C.Compaction.Header.allocation c.storage.base cap) := by
  have valid := model.order.2.1
  have enough : layout.Fits c.storage.cap := by rw [model.cap_eq]; exact fit
  have count_ : c.count = logical.pending.size := model.unread
  have win : c.view 0 c.count = some (full c) := by simp [C.Compaction.Cursor.view,full,C.Compaction.Cursor.count,valid]
  refine ⟨(rt.measure enough valid model.room).trans (congrArg some count_),?_,?_⟩
  · rw [rt.window enough valid model.room,win]
    rfl
  · rw [←model.cap_eq]
    exact rt.free c.close

end ViveProofs.Renderer.Compaction.Into
