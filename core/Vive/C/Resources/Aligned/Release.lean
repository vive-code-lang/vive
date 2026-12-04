-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Aligned.Storage

/-! The deallocation tuple is the original layout of the payload.
A non-null data pointer comes with an outstanding allocation and
its saved base word. At the free hook the original pointer returns. -/
namespace Vive.C.Resources.Aligned

theorem size_arg (g : Geometry) (a : Allocation) (k : Container) :
    argument g a k.extra = (extent k g a).toUInt64 := by
  unfold argument extent Nat.toUInt64
  simp only [UInt64.ofNat_mul,UInt64.ofNat_add,UInt64.ofNat_toNat]

structure Backed (k : Container) (g : Geometry) (m : Pointers) (a : Allocation) : Prop where
  alignment : Alignment g.alignment
  size : extent k g a < 2^64
  issued : ∀ data, a.pointer = some data → ∃ alloc b,
    (plan g.maxAlign (extent k g a).toUInt64 g.alignment alloc).result = some b ∧
      b.data.toNat = data ∧ b.Saved m

def Accurate (text : String) (k : Container) (g : Geometry) (a : Allocation) : Option Receipt → Prop
  | none => a.pointer = none
  | some r => a.pointer = some r.data.toNat ∧ r.bytes.toNat = extent k g a ∧ r.alignment = g.alignment ∧
    ∃ alloc out b n, allocate text g.maxAlign r.bytes r.alignment alloc = some out ∧
      out.result = some b ∧ b.data = r.data ∧ out.request = some n ∧
      n.toNat = size g.maxAlign r.bytes r.alignment ∧ alloc n = some r.base

theorem released (rt : Runtime text) (held : Backed k g m a) :
    ∃ actual, release text k g m a = some actual ∧ Accurate text k g a actual := by
  simp only [release,parsed rt.allocator,rt.endpoint,Option.bind_eq_bind,Option.bind]
  cases eq : a.pointer with
  | none => exact ⟨none,by simp [call,eq],eq⟩
  | some ptr =>
    obtain ⟨alloc,b,result,rfl,saved⟩ := held.issued _ eq
    let bytes := (extent k g a).toUInt64
    have issued := acquire (maxAlign := g.maxAlign) (alloc := alloc) (bytes := bytes) rt.allocator held.alignment
    obtain ⟨n,request_,amount,hook,freed⟩ := original rt.allocator held.alignment issued result saved
    simp only [deallocate,parsed rt.allocator,Option.bind] at freed
    let r := Receipt.mk b.data bytes g.alignment b.base
    refine ⟨some r,?_,eq,Nat.mod_eq_of_lt held.size,rfl,alloc,_,b,n,issued,result,rfl,request_,amount,hook⟩
    simp [call,eq,r,size_arg,freed,bytes]

end Vive.C.Resources.Aligned
