-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Opening

/-! Reserve space for the selected source interval in its
    own backing, after proving both endpoints designate
    originally initialized residents. -/
namespace Vive.Core.Reference.Library.Collection

namespace Cloning
namespace Within

structure Request where
  data : Capacity.State
  valid : data.valid .vector
  low : UInt64
  high : UInt64
  mem : Memory
  policy : RunPolicy
namespace Request
variable (r : Request)
abbrev len := r.data.items.size
abbrev lo := r.low.toNat
abbrev hi := r.high.toNat
abbrev width := r.hi-r.lo
abbrev inRange := r.lo≤r.hi ∧ r.hi≤r.len
theorem sized : r.len<2^64 := Nat.lt_of_le_of_lt r.valid.1 (by have := r.valid.2;change r.data.cap≤2^64-1 at this;omega)
theorem fits : r.width<2^64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.high.toNat_lt
def request : Capacity.Request .vector := ⟨r.data,r.valid,r.width.toUInt64,r.policy,r.mem⟩
def grant := if r.inRange then Capacity.result r.request Opening.method else Capacity.retained r.request false
def before := Value.buffer r.data.cap r.data.items
def vector := Value.buffer r.grant.cap r.data.items
def chosen := r.data.items.extract r.lo r.hi
def begin_ : Builder :=
  ⟨⟨r.data.items.toSubarray,by simpa [Subarray.size,Array.toSubarray] using r.sized,r.policy,r.grant.mem⟩,r.grant.cap,r.data.items,r.low,r.high,.word 0⟩
def args (v t : Option Value) := #[v,word r.low,word r.high,t]
def spec : Adapter.Call :=
  let input := r.args r.before none
  ⟨input,r.mem,r.policy,0,r.grant.ok,if r.grant.ok then r.args none r.begin_.token else input,r.grant.mem⟩
theorem accepted (h : r.grant.ok) : r.inRange ∧ r.grant=Capacity.result r.request Opening.method := by
  by_cases b : r.inRange
  · exact ⟨b,if_pos b⟩
  · rw [grant,if_neg b] at h; contradiction
theorem full (h : r.grant.ok) : r.len+r.width≤r.grant.cap := by
  have a := Capacity.enough r.request false
  have input : r.request.n.toNat=r.width := UInt64.toNat_ofNat_of_lt' r.fits
  obtain ⟨_,v⟩ := r.accepted h
  rw [v] at h ⊢
  rw [input,←(Capacity.granted r.request h).1] at a
  exact a
theorem refused (b : r.inRange) (ok : r.grant.ok=false) : r.grant.cap=r.data.cap := by
  rw [grant,if_pos b] at ok ⊢
  exact (Capacity.denied _ ok).1
end Request
def code (name : String) : List Instr := [
  .step (.len 4 0) 1 1,.step (.cmp .le (.reg 1) (.reg 2)) 2 9,
  .step (.cmp .le (.reg 2) (.reg 4)) 3 9,.step (.bin .sub 5 (.reg 2) (.reg 1)) 4 4,
  .step (.call name [] [0,5] []) 5 9,.step (.set 6 (.reg 1)) 6 6,.step (.set 7 (.reg 2)) 7 7,
  .step (.pack 3 [0,6,7]) 8 8,.ret true,.ret false]
structure Reader (p : Checked) (q : CheckedProc) where
  reserve : Opening.Worker p
  shape : Body q (code reserve.name) 4
def slots (r : Request) (v t len n a z : Option Value) := #[v,word r.low,word r.high,t,len,n,a,z]
def initial (r : Request) := slots r r.before none none none none none
def measured (r : Request) := slots r r.before none (word r.len.toUInt64) none none none
def work (r : Request) (v t a z : Option Value) := slots r v t (word r.len.toUInt64) (word r.width.toUInt64) a z
def ready (r : Request) := work r r.before none none none
variable {r : Request} {p : Checked} {q : CheckedProc} (b : Reader p q)
local notation "op" => runOp r.policy
local notation "go" => run p r.policy q r.mem
private theorem length_ : op (initial r) r.mem (.len 4 0)=.ok ⟨true,measured r,r.mem⟩ := rfl
private theorem ordered : op (measured r) r.mem (.cmp .le (.reg 1) (.reg 2))=.ok ⟨decide (r.lo≤r.hi),measured r,r.mem⟩ := rfl
private theorem bound : op (measured r) r.mem (.cmp .le (.reg 2) (.reg 4))=.ok ⟨decide (r.hi≤r.len),measured r,r.mem⟩ := by
  have eq : IR.Cmp.le.eval r.high r.len.toUInt64=decide (r.hi≤r.len) := by simpa using cmp_le r.high.toNat_lt r.sized
  rw [←eq];rfl
private theorem width (h : r.inRange) : op (measured r) r.mem (.bin .sub 5 (.reg 2) (.reg 1))=.ok ⟨true,ready r,r.mem⟩ := by
  have eq : r.high-r.low=r.width.toUInt64 := by simpa using word_sub h.1
  unfold ready work; rw [←eq];rfl
include b
private theorem frame : Machine.frame q r.spec.args=⟨q,0,initial r⟩ := by
  rw [Machine.frame,entry_vacant_locals b.shape.vacant];rfl
theorem opened (h : r.inRange) :
    Machine.exec p r.policy (n+4) (Machine.frame q r.spec.args) [] r.mem=go n 4 (ready r) := by
  rw [frame b]
  change go (n+4) 0 (initial r)=_
  rw [step (b.shape.site 0) length_,if_pos rfl,step (b.shape.site 1) ordered,decide_eq_true h.1,if_pos rfl,
    step (b.shape.site 2) bound,decide_eq_true h.2,if_pos rfl]
  exact step (b.shape.site 3) (width h)
theorem bad (h : ¬r.inRange) : Returns p r.policy 4 (Machine.frame q r.spec.args) r.mem false r.spec.args r.mem := by
  rw [frame b]
  have done : Returns p r.policy 1 ⟨q,9,measured r⟩ r.mem false r.spec.args r.mem := ⟨_,ret (b.shape.site 9),rfl⟩
  by_cases a : r.lo≤r.hi
  · have trip : go 4 0 (initial r)=go 1 9 (measured r) := by
      have v : ¬r.hi≤r.len := fun b=>h ⟨a,b⟩
      rw [step (b.shape.site 0) length_,if_pos rfl,step (b.shape.site 1) ordered,decide_eq_true a,if_pos rfl,
        step (b.shape.site 2) bound,decide_eq_false v];rfl
    exact done.before trip
  · have trip : go 3 0 (initial r)=go 1 9 (measured r) := by
      rw [step (b.shape.site 0) length_,if_pos rfl,step (b.shape.site 1) ordered,decide_eq_false a];rfl
    exact (done.before trip).extend (by decide)
end Within
end Cloning

end Vive.Core.Reference.Library.Collection
