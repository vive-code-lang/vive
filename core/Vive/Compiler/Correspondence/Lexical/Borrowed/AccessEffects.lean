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
      rcases b with ⟨r,start,len⟩
      cases r with
      | immutable _ => rfl
      | stored id =>
        change m.regions[id]![_]! = n.regions[id]![_]!
        rw [Writes.get,Writes.get,h]
        have := k.isLt
        refine ⟨rfl,?_,?_⟩ <;> split <;> omega
    rw [eq]
  · rfl

theorem observes (op : Access) {d : Borrow} {args : Packet} (h : agree (view d) m n) :
    (op.apply d m args).1 = (op.apply d n args).1 := by
  induction op generalizing d args
  case within op ih =>
    rcases args with _|⟨lo,_|⟨hi,args⟩⟩ <;> try rfl
    cases sel : d.between lo hi with
    | none => simp [Access.apply,sel]
    | some child =>
      simp only [Access.apply,sel]
      apply ih
      exact fun r i loc => h r i (subview (Borrow.between_iff.mp sel).2 r i loc)
  all_goals cases d <;> rcases args with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> try rfl
  · simp only [Access.apply,packed h]
  · simp only [Access.apply,packed h]
  · simp only [Access.apply,writeByte]; split <;> rfl

def changes (op : Access) (d : Borrow) (args : Packet) : Edits :=
  match op,d,args with
  | .store,.bytes b,[i,w] =>
    if i.toNat < b.length ∧ w.toNat < 256 then
      b.region.stored?.toList.map fun r => ⟨r,b.start+i.toNat,w.toUInt8⟩
    else []
  | .within k,b,lo::hi::tail => (b.between lo hi).elim [] (fun v => changes k v tail)
  | _,_,_ => []

theorem exact_edits (op : Access) (d : Borrow) (args : Packet) :
    replay (changes op d args) m = (op.apply d m args).2 := by
  induction op generalizing d args
  case within op ih =>
    rcases args with _|⟨lo,_|⟨hi,args⟩⟩ <;> try rfl
    cases sel : d.between lo hi <;> simp only [changes,Access.apply,sel,Option.elim_some,Option.elim_none,ih]; rfl
  all_goals rcases d with xs|b <;> rcases args with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> try rfl
  rcases b with ⟨r,start,len⟩
  cases r <;> simp [Access.apply,changes,writeByte,ByteView.external,ByteRegion.stored?]
  split <;> rfl

theorem within_view {op : Access} {edit : Change} (h : edit ∈ changes op d args) : op.editing ∧ view d edit.region edit.position := by
  induction op generalizing d args
  case within op ih =>
    rcases args with _|⟨lo,_|⟨hi,args⟩⟩ <;> try contradiction
    cases sel : d.between lo hi <;> simp [changes,sel] at h
    obtain ⟨right,bounds⟩ := ih h
    exact ⟨right,subview (Borrow.between_iff.mp sel).2 _ _ bounds⟩
  all_goals rcases d with xs|b <;> rcases args with _|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩ <;> try contradiction
  rcases b with ⟨r,start,len⟩
  cases r <;> simp only [changes,ByteRegion.stored?,Option.toList,List.map_cons,List.map_nil,ite_self] at h <;> try contradiction
  split at h <;> try contradiction
  cases List.mem_singleton.mp h
  exact ⟨rfl,rfl,by dsimp; omega,by dsimp; omega⟩

theorem authorized {ps : Formals} {env : Roots} (right : ps.access name op) (root : env name = some d) :
    confined (visible true ps env) (changes op d args) := by
  intro w hit
  obtain ⟨editable,bounds⟩ := within_view hit
  exact ⟨name,d,root,by simpa [Formals.access,editable] using right,bounds⟩

theorem readable {ps : Formals} {env : Roots} (right : ps.access name op) (root : env name = some d) :
    inside (view d) (visible false ps env) := by
  obtain ⟨k,hit,_⟩ := Formals.permits_iff.mp right
  have yes : ps.permits name false := Formals.permits_iff.mpr ⟨k,hit,by simp [grants]⟩
  exact fun _ _ h => ⟨name,d,root,yes,h⟩

end Borrowed.Writes

end Vive.Compiler.Correspondence.Lexical
