-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Views.Nested
import Vive.Core.Reference.Library.ByteCopy.Vector

/-! An owned string is created only after its entire source byte
    sequence validates and its aligned byte-vector allocation
    succeeds. The resulting owner contains the identical sequence. -/
namespace Vive.Core.Reference.Library.UTF8

namespace Views

namespace Owned
def request (r : Request) : ByteCopy.Request := ⟨r.view,r.sized,r.mem,r.policy⟩
def ready (r : Request) := validated r.answer
def allocate (r : Request) := ByteCopy.Mode.vector.result (request r)
def reply (r : Request) := if ready r then allocate r else (false,r.mem)
def vector (r : Request) := ByteCopy.Mode.vector.out (request r)
def text (r : Request) := Value.record [vector r]
def slots (r : Request) (dst : Option Value) := #[Bytes.view r.view,dst]
def output (r : Request) := slots r (if (reply r).1 then some (text r) else none)
def spec (r : Request) : Adapter.Call :=
  ⟨slots r none,r.mem,r.policy,r.len,(reply r).1,output r,(reply r).2⟩
def physical (r : Request) := Collection.Construction.Text.alignUp r.len
def permit (r : Request) := Reference.request r.policy r.mem (physical r)
theorem accepts (r : Request) : (spec r).ok ↔
    Clean r.data r.len ∧ r.len ≤ 2^63-1 ∧ (permit r).1 := by
  have eq : ready r ↔ Clean r.data r.len := Borrow.accepts r
  have fits : ByteCopy.Mode.vector.accepts (request r) ↔ r.len≤2^63-1 := by
    simp [ByteCopy.Mode.accepts,Collection.Construction.Text.max,request]
  by_cases h : ready r
  · simp [spec,reply,allocate,ByteCopy.Mode.result,h,eq.mp h,fits]
    split <;> simp_all <;> first | rfl | omega
  · have no : ¬ Clean r.data r.len := fun y => h (eq.mpr y)
    simp [spec,reply,h,no]
theorem invalid (r : Request) (h : ¬Clean r.data r.len) : reply r=(false,r.mem) := by
  have no : ¬ready r := fun y => h ((Borrow.accepts r).mp y)
  simp [reply,no]
theorem account (r : Request) (ok : (spec r).ok) : (reply r).2.held=r.mem.held+physical r := by
  have ready_ : ready r := (Borrow.accepts r).mpr ((accepts r).mp ok).1
  have paid := ByteCopy.held .vector (request r)
  have a : (allocate r).1 := by simpa [spec,reply,ready_] using ok
  rw [reply,if_pos ready_]
  change (allocate r).2.held=r.mem.held+(if (allocate r).1 then physical r else 0) at paid
  simpa [a] using paid
def cells (r : Request) : Collection.Octets.Buffer := ⟨ByteCopy.pack r.data r.len,ByteCopy.valid r.data r.len⟩
def source (r : Request) : Collection.Input :=
  let input : Collection.Input := {scalar:=fun _=>r.len.toUInt64,policy:=r.policy,mem:=(reply r).2}
  input.bind Plan.bytes (physical r,cells r)
theorem value (r : Request) : Collection.value (source r) Plan.string=text r := by
  change Value.record [Value.record [Collection.Store.raw ((source r).store Plan.bytes),.word r.len.toUInt64]] = _
  simp only [source,Collection.Input.bound]; rfl
theorem length (r : Request) : total .string (source r)=r.len := by
  change Collection.Store.len ((source r).store Plan.bytes)=_
  simp [source,Collection.Store.len,Plan.bytes,cells]
theorem equal (r : Request) : Agree (bytes .string (source r)) r.data r.len := by
  intro i h
  change Collection.Octets.at_ (Collection.Store.range ((source r).store Plan.bytes)) i=_
  simp only [source,Collection.Input.bound]
  change Collection.Octets.at_ (ByteCopy.pack r.data r.len).toSubarray i=_
  rw [Collection.Octets.at_,Collection.Store.denseGet,ByteCopy.element h]; rfl
theorem clean (r : Request) (ok : (spec r).ok) : valid .string (source r) := by
  rw [valid,length,←UTF8.success,(equal r).scan,UTF8.success]
  exact ((accepts r).mp ok).1
theorem fitted (r : Request) (ok : (spec r).ok) : Fits .string (full .string (source r)) :=
  (clean r ok).full (by rw [bounded,length]; exact r.sized)
end Owned
end Views

end Vive.Core.Reference.Library.UTF8
