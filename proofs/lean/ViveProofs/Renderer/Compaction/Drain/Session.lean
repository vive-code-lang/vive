-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Compaction.Drain.Family
import Vive.Core.Reference.Library.VectorInto.Journal

/-! A session passes each returned descriptor into the next worker.
An emitted call chain opens the drain. Its range contracts determine
precisely which physical cells will be returned or released. -/
namespace ViveProofs.Renderer.Compaction.Drain
open Vive Core Core.Reference Reference.Library
open VectorInto (Request Event walk)
open VectorDrain (cursor selected outside)
open C.Compaction.Drain (resident Reads output)
open C.Compaction.Into (full)
open C.Compaction.Rearrange (Pair)

def begun (x : Rearrange.Input) : Request := ⟨x.cap,cursor x,x.mem,x.policy⟩

namespace Family
variable (f : Family g l ty) {layout : C.Compaction.Layout}

/-- Reads and both settlement options are available at each prefix.
The early close is available for disposable element types. -/
structure Choices (layout : C.Compaction.Layout) (r : Request) (c : Token) : Prop where
  fit : r.value.pending.size < 2^64
  slice : (VectorDrain.slice r).runs g f.view.image.input.proc 4
  count : (VectorDrain.length r).runs g f.count.image.input.proc 4
  interval : Projection layout r c
  discard : ∀ (d : Finalizer g l ty) s, s resident = some (.cursor c) → Discard d.image d.method r c s
  actions : ∀ s, s resident = some (.cursor c) →
    Reads f.view.image.worker f.view.image.lookup s 4 (.view (full c)) ∧
    Reads f.count.image.worker f.count.image.lookup s 4 (.word r.value.pending.size.toUInt64) ∧
    Settlement f.recover.image ⟨r,fit⟩ c s ∧ ∀ d : Disposable g l ty, Disposal d.image d.method r c s

theorem choices (r : Request) (c : Token) (fit : layout.Fits r.cap) (small : layout.bits ≤ 64) (m : c.Models r.cap r.value) :
    f.Choices layout r c := by
  have n : r.value.pending.size < 2^64 := C.Compaction.Into.fits64 fit small (by have := m.unread; have := m.order; omega)
  let slice_ := fun (s : State) (v : s resident = some (.cursor c)) => slice f.view.image f.view.method r m fit v
  let count_ := fun (s : State) (v : s resident = some (.cursor c)) => length f.count.image f.count.method r m v
  let init : State := fun _ => some (.cursor c)
  refine ⟨n,(slice_ init rfl).1,(count_ init rfl).1,(slice_ init rfl).2.2,fun d _ live => discard d.image d.method r m live,?_⟩
  exact fun s live => ⟨(slice_ s live).2.1,(count_ s live).2,finish f.recover.image f.recover.method ⟨r,n⟩ m live,
    fun d => close d.image d.method r m live⟩

def Session (layout : C.Compaction.Layout) (r : Request) (c : Token) : List (Event Value) → Token → Prop
  | [],last => f.Choices layout r c ∧ c = last
  | (b,v)::rest,last =>
    f.Choices layout r c ∧ ∃ next, Yield (f.pop b).image (VectorDrain.pop b r) c next v ∧
      Session layout {r with value := (VectorInto.visit b r.value).1} next rest last

theorem visits (r : Request) (c : Token) (bs : List Bool)
    (fit : layout.Fits r.cap) (small : layout.bits ≤ 64) (m : c.Models r.cap r.value) :
    let j := walk r.value bs
    ∃ last : Token, f.Session layout r c j.events last ∧ last.Models r.cap j.final ∧
      last.storage.base = c.storage.base ∧ last.storage.data = c.storage.data := by
  induction bs generalizing c r with
  | nil => exact ⟨c,⟨f.choices r c fit small m,rfl⟩,m,rfl,rfl⟩
  | cons b bs ih =>
    have here := f.choices r c fit small m
    obtain ⟨d,valid,base,cells,step,_⟩ := take (f.pop b).image (f.pop b).method r m fit
    obtain ⟨last,tail,end_,addr,data⟩ := ih {r with value := (VectorInto.visit b r.value).1} d fit valid
    exact ⟨last,⟨here,d,step,tail⟩,end_,addr.trans base,data.trans cells⟩

theorem roundTrip (x : Rearrange.Input) (valid : x.valid) (bs : List Bool)
    (b : C.Compaction.Buffer Value) (m : b.Models x.cap x.xs.toArray)
    (fit : layout.Fits x.cap) (small : layout.bits ≤ 64) (args : Pair s b x.first.toNat x.stop.toNat) :
    let j := walk (cursor x) bs
    let op := f.start.image
    let n := VectorDrain.beginSteps x
    (VectorDrain.begin_ x).runs g op.input.proc n ∧ VectorInto.Partition (cursor x) bs j ∧
      selected x = j.front ++ j.final.unread ++ j.back.reverse ∧
      ∃ post c last, op.worker.Completes op.lookup op.worker.entry s ⟨true,post,n,[]⟩ ∧
        post output = some (.cursor c) ∧ Initial b x c ∧ f.Session layout (begun x) c j.events last ∧
        last.Models x.cap j.final ∧ last.finish.Models x.cap (outside x).toArray ∧
        last.storage.base = b.base ∧ last.storage.data = c.storage.data ∧
        last.read = (outside x).length+j.front.length ∧ last.storage.len = b.len-j.back.length ∧
        last.count = x.stop.toNat-x.first.toNat-bs.length := by
  intro j op n
  have parts : VectorInto.Partition (cursor x) bs j := VectorInto.partition _ _
  have full_ : (cursor x).unread = selected x := by simp [cursor]
  have ord : selected x = j.front ++ j.final.unread ++ j.back.reverse := full_.symm.trans parts.order
  obtain ⟨src,post,run_,result⟩ := begin_ op f.start.method x m args
  simp only [if_pos valid] at result
  simp only [VectorDrain.begin_,decide_eq_true valid] at run_
  obtain ⟨c,arg,init⟩ := result
  obtain ⟨last,path,model,base,data⟩ := f.visits (begun x) c bs fit small init.model
  change last.Models x.cap j.final at model
  have preserved : j.final.kept = (outside x).toArray := parts.kept
  have end_ := survivors model
  rw [preserved] at end_
  have index : last.read = (outside x).length+j.front.length := by
    rw [model.read_eq,model.kept_eq,preserved,parts.holes]
    simp [cursor]
  have total := VectorDrain.lengths x valid
  have size : b.len = x.xs.length := by simpa using m.size
  have split_ : (selected x).length = j.front.length + j.final.unread.length + j.back.length := by
    simpa only [List.length_append,List.length_reverse] using congrArg List.length ord
  have extent := model.len_eq
  have unread := parts.length
  rw [full_,show (selected x).length = x.stop.toNat-x.first.toNat from Rearrange.width _ valid.2] at unread
  exact ⟨src,parts,ord,post,c,last,run_,arg,init,path,model,end_,base.trans init.frame.base,data,index,by omega,
    model.unread.trans ((Compaction.pending_size _).trans unread)⟩

end Family
end ViveProofs.Renderer.Compaction.Drain
