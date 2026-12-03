-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Footprint

/-! Each primitive observation depends only on its view's bytes.
    Its write list records exactly the successful authorized store
    to the absolute location selected by the source index. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Borrowed.Writes

private theorem packed {b : ByteView} (h : agree (view (.bytes b)) m n) (offset : UInt64) (l : ByteLayout) :
    readPacked b m offset l = readPacked b n offset l := by
  unfold readPacked
  split
  · rename_i fits
    have eq : FieldSlice.regionOctets b m offset.toNat l = FieldSlice.regionOctets b n offset.toNat l := by
      unfold FieldSlice.regionOctets
      apply congrArg List.ofFn
      funext k
      rw [Writes.get,Writes.get,h]
      have := k.isLt
      refine ⟨rfl,?_,?_⟩ <;> split <;> omega
    rw [eq]
  · rfl

theorem observes (op : Access) {d : Borrow} {args : Packet} (h : agree (view d) m n) :
    (op.apply d m args).1 = (op.apply d n args).1 := by
  cases op <;> cases d <;> rcases args with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> try rfl
  · simp only [Access.apply,packed h]
  · simp only [Access.apply,packed h]
  · simp only [Access.apply,writeByte]; split <;> rfl

def changes (op : Access) (d : Borrow) (args : Packet) : Edits :=
  match op,d,args with
  | .store,.bytes b,[i,w] =>
    if i.toNat < b.length ∧ w.toNat < 256 then [⟨b.region,b.start+i.toNat,w.toUInt8⟩] else []
  | _,_,_ => []

theorem exact_edits (op : Access) (d : Borrow) (args : Packet) :
    replay (changes op d args) m = (op.apply d m args).2 := by
  cases op <;> cases d <;> rcases args with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> try rfl
  simp only [Access.apply,changes,writeByte]; split <;> rfl

theorem authorized {ps : Formals} {env : Roots} (right : ps.access name op) (root : env name = some d) :
    confined (visible true ps env) (changes op d args) := by
  unfold changes
  split
  · split
    · rename_i ok
      change ps.permits name true = true at right
      intro w hit
      cases List.mem_singleton.mp hit
      exact ⟨name,_,root,right,rfl,by dsimp; omega,by dsimp; omega⟩
    · simp [confined]
  · simp [confined]

theorem readable {ps : Formals} {env : Roots} (right : ps.access name op) (root : env name = some d) :
    inside (view d) (visible false ps env) := by
  obtain ⟨k,hit,_⟩ := Formals.permits_iff.mp right
  have yes : ps.permits name false := Formals.permits_iff.mpr ⟨k,hit,by simp [grants]⟩
  exact fun _ _ h => ⟨name,d,root,yes,h⟩

end Borrowed.Writes

end Vive.Compiler.Correspondence.Lexical
