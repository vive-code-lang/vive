-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Compiler.Correspondence.ResidentEdit.Frame

/-! A cell admits only index zero. The buffer keeps capacity one while
    the handler owns its item. Neither conversion changes memory. -/
namespace Vive.Compiler.Correspondence.ResidentEdit.Given
open Core Reference
variable {b : Case}

private theorem single (u : Given b) (k : b.kind = .cell) : ∃ v, u.x.owner = .cell v := by
  have eq := u.kind.trans k
  cases h : u.x.owner <;> simp [h,Container.kind] at eq
  exact ⟨_,rfl⟩

theorem cellGuard (u : Given b) (k : b.kind = .cell) : decide (u.x.index < 1) = b.present := by
  obtain ⟨v,h⟩ := u.single k
  rw [←u.hit,Input.read,h]
  have iff_ : u.x.index < 1 ↔ u.x.index = 0 := by
    rw [UInt64.lt_iff_toNat_lt,←UInt64.toNat_inj]
    change u.x.index.toNat < 1 ↔ u.x.index.toNat = 0
    omega
  by_cases zero : u.x.index = 0 <;> simp [Container.load,iff_,zero]

private theorem contents (u : Given b) (k : b.kind = .cell) (ok : b.present = true) :
    u.x.owner.value = .buffer 1 #[u.x.old] ∧ u.x.vacant = .buffer 1 #[] ∧
      u.y.owner u.x = .buffer 1 #[u.y.item] := by
  obtain ⟨v,h⟩ := u.single k
  have hit := u.active ok
  simp only [Input.read,h,Container.load] at hit
  split at hit <;> try contradiction
  rename_i zero
  simp [Input.vacant,Answer.owner,Container.value,Container.put,h,zero,Option.some.inj hit]

theorem storage (u : Given b) (k : b.kind = .cell) (ok : b.present = true) {narrow : Bool}
    (slot : liveAt s src = .ok (u.env.object (if narrow then .updated else .owner))) :
    runOp p s m (.cellStorage dst src narrow) =
      .ok ⟨true,(s.set! src none).set! dst (some (u.env.object (if narrow then .updated else .owner))),m⟩ := by
  obtain ⟨before,_,after⟩ := u.contents k ok
  cases narrow <;> simp [env,object,before,after] at slot ⊢
  all_goals simp [runOp,readBuffer,slot,bind,Except.bind,pure,Except.pure]

theorem takeSingle (u : Given b) (k : b.kind = .cell) (ok : b.present = true)
    (slot : liveAt s src = .ok u.x.owner.value) :
    runOp p s m (.take src dst) = .ok ⟨true,(s.set! src (some u.x.vacant)).set! dst (some u.x.old),m⟩ := by
  obtain ⟨before,gap,_⟩ := u.contents k ok
  rw [before] at slot
  rw [take_buffer slot,gap]
  rfl

theorem putSingle (u : Given b) (k : b.kind = .cell) (ok : b.present = true)
    (slot : liveAt s dst = .ok u.x.vacant) (item : liveAt s src = .ok u.y.item) :
    runOp p s m (.put dst src) = .ok ⟨true,(s.set! src none).set! dst (some (u.y.owner u.x)),m⟩ := by
  obtain ⟨_,gap,after⟩ := u.contents k ok
  rw [gap] at slot
  rw [put_at slot item,after]
  rfl

end Vive.Compiler.Correspondence.ResidentEdit.Given
