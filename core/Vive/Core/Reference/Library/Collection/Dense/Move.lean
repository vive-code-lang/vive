-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Capacity.Model
import Vive.Core.Reference.Library.Body

/-! The selected compaction loop transfers an arbitrary resident
    sequence into a reserved destination. It neither invokes the
    allocator nor destroys a resident along the way. -/
namespace Vive.Core.Reference.Library.Collection

namespace Dense

abbrev Buffer := Capacity.State
def box (v : Buffer) := Value.buffer v.cap v.items
def owned (v : Buffer) := some (box v)
def prefix_ (v : Buffer) (n : Nat) := {v with items:=(v.items.toList.take n).toArray}
def suffix (v : Buffer) (n : Nat) := v.items.toList.drop n
def extend (v : Buffer) (xs : List Value) := {v with items:=(v.items.toList ++ xs).toArray}
def push (v : Buffer) (x : Value) := {v with items:=v.items.push x}
@[simp] theorem append_nil (v : Buffer) : extend v []=v := by simp [extend]
@[simp] theorem append_push (v : Buffer) (x : Value) (xs : List Value) :
    extend (push v x) xs=extend v (x::xs) := by simp [extend,push,List.append_assoc]

namespace Move
open Machine
def cursor (src : Buffer) (holes : Nat) (tail : List Value) := Value.compact src.cap ⟨src.items,holes,tail⟩
def args (src dst : Buffer) (h xs) := #[some (cursor src h xs),owned dst,none]
def out (src dst : Buffer) := #[none,owned dst,owned src]
private def slots (src dst : Buffer) (h xs) := #[some (cursor src h xs),owned dst,none,none]
private def done (src dst : Buffer) := #[none,owned dst,owned src,none]
def code : List Instr :=
  [.step (.compactNext 0 3) 1 2,.step (.put 1 3) 0 1,.step (.compactClose 2 0) 3 2,.ret true]
abbrev Body_ (q : CheckedProc) := Body q code 1
variable {src dst : Buffer} {xs : List Value}
private theorem enter (c : Body_ q) (space : dst.len < dst.cap) :
    run p pol q m (n+2) 0 (slots src dst h (x::xs))=run p pol q m n 0 (slots src (push dst x) (h+1) xs) := by
  let mid := (slots src dst (h+1) xs).set! 3 (some x)
  have read : runOp pol (slots src dst h (x::xs)) m (.compactNext 0 3)=.ok ⟨true,mid,m⟩ := rfl
  have write : runOp pol mid m (.put 1 3)=.ok ⟨true,slots src (push dst x) (h+1) xs,m⟩ := by
    have ok : readBuffer mid 1=.ok (dst.cap,dst.items) := rfl
    have room : ¬dst.items.size≥dst.cap := Nat.not_le.mpr space
    simp only [runOp,ok,bind,Except.bind,if_neg room]; rfl
  exact (step (c.site 0) read).trans (step (c.site 1) write)
private theorem loop (c : Body_ q) (space : dst.len+xs.length≤dst.cap) :
    Returns p pol (2*xs.length+3) ⟨q,0,slots src dst h xs⟩ m true (out src (extend dst xs)) m := by
  induction xs generalizing h dst with
  | nil =>
    let s := slots src dst h []
    have end_ : runOp pol s m (.compactNext 0 3)=.ok ⟨false,s,m⟩ := rfl
    let empty : Core.Compaction Value := ⟨src.items,h,([]:List Value)⟩
    have src_ : readCompact s 0=.ok (src.cap,empty) := rfl
    have held : empty.close=some src.items := by simp [empty,Compaction.close,Compaction.finish,Compaction.contents]
    have close : runOp pol s m (.compactClose 2 0)=.ok ⟨true,done src dst,m⟩ := by
      simp only [runOp,src_,held,bind,Except.bind,pure,Except.pure]; rfl
    rw [append_nil]
    exact ⟨done src dst,(step (c.site 0) end_).trans ((step (c.site 2) close).trans (ret (c.site 3))),rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons] at space
    have length : (push dst x).len = dst.len+1 := by simp [push,Capacity.State.len]
    have rest := ih (h:=h+1) (dst:=push dst x) (by change (push dst x).len+xs.length≤dst.cap; rw [length]; omega)
    rw [append_push] at rest
    exact rest.before (enter c (by omega))
theorem moved (c : Body_ q) (space : dst.len+xs.length ≤ dst.cap) :
    Returns p pol (2*xs.length+3) (Machine.frame q (args src dst h xs)) m true (out src (extend dst xs)) m := by
  rw [Machine.frame,entry_vacant_locals c.vacant]
  exact loop c space
end Move
end Dense

end Vive.Core.Reference.Library.Collection
