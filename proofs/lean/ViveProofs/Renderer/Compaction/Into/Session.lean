-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Compaction.Into.Family
import Vive.Core.Reference.Library.VectorInto.Journal

/-! Compose the parsed iterator workers. Each public call has its own
frame; the caller passes the descriptor returned by the preceding
call. The front and back operations share the same backing. -/
namespace ViveProofs.Renderer.Compaction.Into
open Vive Core Core.Reference Reference.Library
open VectorInto (Request Event walk)
open C.Compaction.Into (resident dst referenced borrowed)
abbrev Token := C.Compaction.Cursor Value
abbrev Frame := C.Compaction.State Value

def Site.executes (v : Site g l ty kind) (call : Adapter.Call) (s : Frame) (out : C.Compaction.Exit Value) :=
  call.runs g v.image.input.proc out.steps ∧ v.image.worker.Completes v.image.lookup v.image.worker.entry s out

namespace Family
variable (f : Family g l ty) {layout : C.Compaction.Layout}

/-- Both queries can be made on the current descriptor. The view
retains its backing range and points to its first unread object. -/
def Measurements (r : Request) (p : Token) :=
  ∃ bound : r.value.pending.size < 2^64, ∀ s : Frame, s resident = some (.cursor p) →
    f.count.executes (VectorInto.Query.length.call r) s ⟨true,(referenced s).write dst (.word r.value.pending.size.toUInt64),4,[]⟩ ∧
    f.view.executes (VectorInto.slice ⟨r,bound⟩) s ⟨true,borrowed s p,5,[]⟩

theorem bounded {r : Request} {p : Token} (fit : layout.Fits r.cap) (small : layout.bits ≤ 64)
    (m : p.Models r.cap r.value) : r.value.pending.size < 2^64 := by
  have := m.unread
  have := m.order
  exact C.Compaction.Into.fits64 fit small (by omega)

private theorem measure {r : Request} {p : Token} (fit : layout.Fits r.cap) (small : layout.bits ≤ 64)
    (m : p.Models r.cap r.value) : f.Measurements r p := by
  refine ⟨bounded fit small m,fun s given => ?_⟩
  obtain ⟨a,b,_⟩ := slice f.view.image f.view.method ⟨r,bounded fit small m⟩ m fit given
  exact ⟨length f.count.image f.count.method r m given,a,b⟩

/-- A success publishes one element. Refusal preserves the caller's
destination even if older bytes are still present there. -/
def Delivered (back : Bool) (r : Request) (p q : Token) (x : Option Value) :=
  let item := f.take back
  let call := (VectorInto.Query.pop back).call r
  call.ok = x.isSome ∧ ∀ s : Frame, s resident = some (.cursor p) → ∃ t,
    item.executes call s ⟨x.isSome,t,4,[]⟩ ∧ t resident = some (.cursor q) ∧
    t dst = (x.map C.Compaction.Local.item <|> s dst)

private theorem project (r : Request) (p : Token) (back : Bool) (fit : layout.Fits r.cap) (m : p.Models r.cap r.value) :
    let (logical,x) := VectorInto.visit back r.value
    ∃ q : Token, q.Models r.cap logical ∧ q.storage.base = p.storage.base ∧ q.storage.data = p.storage.data ∧
      f.Delivered back r p q x := by
  let op := f.take back
  let init : Frame := fun loc => if loc = resident then some (.cursor p) else none
  cases h : VectorInto.pop back r.value with
  | none =>
    simp only [VectorInto.visit,h]
    refine ⟨p,m,rfl,rfl,?_,?_⟩
    · simp [VectorInto.Query.call,VectorInto.visit,h]
    · intro s arg
      obtain ⟨source,_,_,target,rest⟩ := exhausted op.image op.method r m arg h
      exact ⟨_,⟨source,target⟩,(rest resident (by decide)).trans arg,rest dst (by decide)⟩
  | some a =>
    obtain ⟨x,d⟩ := a
    simp only [VectorInto.visit,h]
    obtain ⟨_,ok,_,_,_,_,base,data,next⟩ := Into.take op.image op.method r m fit (s := init) (by simp [init]) h
    refine ⟨_,next,base,data,ok,?_⟩
    intro s arg
    obtain ⟨source,_,_,target,_⟩ := Into.take op.image op.method r m fit arg h
    have post := C.Compaction.Into.delivered_places op.image.worker.locals.isEmpty s (C.Compaction.Into.advanced p back) (.item x)
    exact ⟨_,⟨source,target⟩,post.1,post.2.1⟩

def Session (r : Request) (c : Token) : List (Event Value) → Token → Prop
  | [],last => f.Measurements r c ∧ c = last
  | (b,v)::rest,last =>
    f.Measurements r c ∧ ∃ next, f.Delivered b r c next v ∧
      Session {r with value := (VectorInto.visit b r.value).1} next rest last

theorem visits (r : Request) (c : Token) (choices : List Bool) (fit : layout.Fits r.cap) (small : layout.bits ≤ 64)
    (model : c.Models r.cap r.value) :
    let j := walk r.value choices
    ∃ last : Token, f.Session r c j.events last ∧ last.Models r.cap j.final ∧
      last.storage.base = c.storage.base ∧ last.storage.data = c.storage.data := by
  induction choices generalizing r c with
  | nil => exact ⟨c,⟨f.measure fit small model,rfl⟩,model,rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨q,holds,addr,cells,read⟩ := f.project r c b fit model
    obtain ⟨t,rest,done,base,data⟩ := ih {r with value := (VectorInto.visit b r.value).1} q fit holds
    exact ⟨t,⟨f.measure fit small model,q,read,rest⟩,done,base.trans addr,data.trans cells⟩

def Close (r : VectorInto.Consuming) (p : Token) :=
  p.compacted.Models r.val.cap r.val.value.finish ∧ ∀ s : Frame, s resident = some (.cursor p) →
    (∃ t, f.finish.executes (VectorInto.remaining r.val) s ⟨true,t,Core.Compaction.Finish.cost r.val.value+3,[]⟩ ∧
      t dst = some (.buffer p.compacted)) ∧
    f.free.executes (VectorInto.release r) s (C.Compaction.Into.dispose s p)

private theorem close_ (last : VectorInto.Consuming) (p : Token) (model : p.Models last.val.cap last.val.value) :
    f.Close last p := by
  refine ⟨model.compacted,?_⟩
  intro s param
  obtain ⟨one,t,two,store,_⟩ := remaining f.finish.image f.finish.method last.val model param
  obtain ⟨before,after,_⟩ := release f.free.image f.free.method last model param
  exact ⟨⟨t,⟨one,two⟩,store⟩,before,after⟩

def request (r : VectorInto.Start) : Request := ⟨r.cap,.start r.value,r.mem,r.policy⟩

/-- A public iterator has a live middle between the front and back
deliveries. Both the Reference worker and its named C worker produce
every recorded item. The closing options apply at every prefix. -/
theorem roundTrip (r : VectorInto.Start) (b : C.Compaction.Buffer Value) (choices : List Bool)
    (model : b.Models r.cap r.value) (fit : layout.Fits r.cap) (small : layout.bits ≤ 64) :
    let init := request r
    let j := walk init.value choices
    (∀ s : Frame, s C.Compaction.Into.src = some (.buffer b) →
      f.start.executes (VectorInto.begin_ r) s ⟨true,C.Compaction.Into.started s b,3,[]⟩) ∧
    VectorInto.Partition init.value choices j ∧
    r.value.toList = j.front ++ j.final.finish.toList ++ j.back.reverse ∧
    ∃ p : Token, f.Session init (b.openAt 0) j.events p ∧ p.Models r.cap j.final ∧
      p.storage.base = b.base ∧ p.storage.data = b.data ∧
      p.read = j.front.length ∧ p.storage.len = b.len-j.back.length ∧
      p.count = r.value.size - choices.length ∧
      ∃ last : VectorInto.Consuming, last.val = {init with value := j.final} ∧ f.Close last p := by
  intro init j
  have partition : VectorInto.Partition init.value choices j := VectorInto.partition init.value choices
  have all : init.value.unread = r.value.toList := by simp [request,init,Core.Compaction.start]
  have kept : j.final.kept = #[] := partition.kept
  have ord : r.value.toList = j.front ++ j.final.unread ++ j.back.reverse := all.symm.trans partition.order
  have size : b.len = j.front.length + j.final.unread.length + j.back.length := by
    rw [model.size]
    simpa only [Array.length_toList,List.length_append,List.length_reverse] using congrArg List.length ord
  have startModel : (b.openAt 0).Models init.cap init.value := by
    simpa [init,request] using model.openAt (Nat.zero_le _)
  obtain ⟨p,session,m,base,data⟩ := f.visits init (b.openAt 0) choices fit small startModel
  change p.Models r.cap j.final at m
  have index : p.read = j.front.length := by
    rw [m.read_eq,m.kept_eq,kept,partition.holes]
    simp [init,request,Core.Compaction.start]
  have len := m.len_eq
  have n := partition.length
  rw [all,Array.length_toList] at n
  let last : VectorInto.Consuming := ⟨{init with value := j.final},kept,bounded (r := {init with value := j.final}) fit small m⟩
  refine ⟨?_,partition,?_,p,session,m,base,data,index,by omega,?_,last,rfl,f.close_ last p m⟩
  · intro s arg
    obtain ⟨one,two,_⟩ := begin_ f.start.image f.start.method r model arg
    exact ⟨one,two⟩
  · simpa [Core.Compaction.finish,Core.Compaction.contents,kept] using ord
  · exact m.unread.trans ((Core.Compaction.pending_size _).trans n)

end Family
end ViveProofs.Renderer.Compaction.Into
