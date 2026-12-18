-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Transfers

/-! A native action takes typed operands from the frame. A refusal returns
without an edit. An out-of-range access or indeterminate read has no reply.
The address returned by last refers into the original backing. -/
namespace Vive.C.Compaction

structure Address (α : Type) where
  storage : Buffer α
  index : Nat

inductive Call (buf cursor item : Type) where
  | start (b : buf) (first : Nat)
  | stop (s : cursor)
  | next (s : cursor)
  | nextBack (s : cursor)
  | keep (s : cursor) (x : item)
  | last (s : cursor)

inductive Reply (buf cursor item pointer : Type) where
  | refused
  | opened (s : cursor)
  | closed (b : buf)
  | taken (s : cursor) (x : item)
  | kept (s : cursor)
  | borrowed (p : pointer)

abbrev NativeCall (α : Type) := Call (Buffer α) (Cursor α) α
abbrev LogicalCall (α : Type) := Call (Array α) (Core.Compaction α) α
abbrev NativeReply (α : Type) := Reply (Buffer α) (Cursor α) α (Address α)
abbrev LogicalReply (α : Type) := Reply (Array α) (Core.Compaction α) α α

def Reply.success : Reply b c i a → Bool
  | .refused => false
  | _ => true

def LogicalCall.apply : LogicalCall α → LogicalReply α
  | .start b n => if n ≤ b.size then .opened (.startAt b n) else .refused
  | .stop c => c.close.elim .refused .closed
  | .next c => c.next.elim .refused fun (x,d) => .taken d x
  | .nextBack c => c.nextBack.elim .refused fun (x,d) => .taken d x
  | .keep c x => (c.keep x).elim .refused .kept
  | .last c => c.kept.back?.elim .refused .borrowed

def LogicalCall.elidable : LogicalCall α → Prop
  | .start b n => n ≤ b.size
  | .stop c => c.unread = []
  | .next c => c.next.isSome
  | .keep c x => (c.keep x).isSome
  | _ => False

def Buffer.load (b : Buffer α) (i : Nat) := if i < b.cap then b.data i else none

def NativeCall.apply (skip : Bool) : NativeCall α → Option (NativeReply α)
  | .start b n => if skip || n ≤ b.len then some (.opened (b.openAt n)) else some .refused
  | .stop s => if skip then some (.closed s.finish)
    else if s.kept = s.read ∨ s.read = s.storage.len then some (.closed s.close) else some .refused
  | .next s => if skip || s.read < s.storage.len then
      (s.storage.load s.read).map (.taken s.advance) else some .refused
  | .nextBack s => if s.read < s.storage.len then
      (s.storage.load (s.storage.len-1)).map (.taken s.retreat) else some .refused
  | .keep s x => if skip || s.kept < s.read then
      if s.kept < s.storage.cap then some (.kept (s.keep x)) else none
    else some .refused
  | .last s => if s.kept ≠ 0 then
      if s.kept-1 < s.storage.cap then some (.borrowed ⟨s.storage,s.kept-1⟩) else none
    else some .refused

inductive Arguments (cap : Nat) : NativeCall α → LogicalCall α → Prop where
  | start (h : b.Models cap xs) : Arguments cap (.start b n) (.start xs n)
  | stop (h : s.Models cap c) : Arguments cap (.stop s) (.stop c)
  | next (h : s.Models cap c) : Arguments cap (.next s) (.next c)
  | nextBack (h : s.Models cap c) : Arguments cap (.nextBack s) (.nextBack c)
  | keep (h : s.Models cap c) : Arguments cap (.keep s x) (.keep c x)
  | last (h : s.Models cap c) : Arguments cap (.last s) (.last c)

inductive Matches (cap : Nat) : NativeReply α → LogicalReply α → Prop where
  | refused : Matches cap .refused .refused
  | opened (h : s.Models cap c) : Matches cap (.opened s) (.opened c)
  | closed (h : b.Models cap xs) : Matches cap (.closed b) (.closed xs)
  | taken (h : s.Models cap c) : Matches cap (.taken s x) (.taken c x)
  | kept (h : s.Models cap c) : Matches cap (.kept s) (.kept c)
  | borrowed (h : p.storage.load p.index = some x) : Matches cap (.borrowed p) (.borrowed x)

theorem Matches.success (h : Matches cap x y) : x.success = y.success := by cases h <;> rfl

private theorem next_nil (c : Core.Compaction α) (empty : c.next = none) : c.unread = [] := by
  obtain ⟨k,h,xs,rfl⟩ := c.as_mk
  cases xs <;> simp_all

private theorem back_nil (c : Core.Compaction α) (empty : c.nextBack = none) : c.unread = [] := by
  obtain ⟨k,h,xs,rfl⟩ := c.as_mk
  cases last : xs.getLast? with
  | none => simpa using List.getLast?_eq_none_iff.mp last
  | some y =>
    obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp last
    rw [Core.Compaction.nextBack_append] at empty
    contradiction

theorem Arguments.step (h : Arguments cap instr source) (safe : skip = true → source.elidable) :
    ∃ reply, instr.apply skip = some reply ∧ Matches cap reply source.apply := by
  cases h with
  | @start b n xs h =>
    by_cases ok : n ≤ b.len
    · refine ⟨.opened (b.openAt n),by simp [NativeCall.apply,ok],?_⟩
      simpa [LogicalCall.apply,←h.size,ok] using Matches.opened (h.openAt ok)
    · have check : skip = false := by simpa [LogicalCall.elidable,←h.size,ok] using safe
      exact ⟨.refused,by simp [NativeCall.apply,check,ok],by simp [LogicalCall.apply,←h.size,ok,Matches.refused]⟩
  | @stop s c h =>
    cases result : c.close with
    | some xs =>
      obtain ⟨test,post⟩ := h.close result
      refine ⟨.closed s.close,?_,by simpa [LogicalCall.apply,result] using Matches.closed post⟩
      cases skip
      · simp [NativeCall.apply,test]
      · simp [NativeCall.apply,h.finish (safe rfl)]
    | none =>
      have invalid : c.holes ≠ 0 ∧ c.unread.length ≠ 0 := by simpa [Core.Compaction.close] using result
      have no : ¬ (s.kept = s.read ∨ s.read = s.storage.len) := by have := h.len_eq; have := h.read_eq; omega
      have check : skip = false := by cases skip; rfl; exact (invalid.2 (by rw [safe rfl]; rfl)).elim
      exact ⟨.refused,by simp [NativeCall.apply,no,check],by simp [LogicalCall.apply,result,Matches.refused]⟩
  | @next s c h =>
    cases result : c.next with
    | some pair =>
      obtain ⟨x,d⟩ := pair
      obtain ⟨lt,read,post⟩ := h.next result
      refine ⟨.taken s.advance x,?_,by simpa [LogicalCall.apply,result] using Matches.taken (x := x) post⟩
      simp [NativeCall.apply,lt,Buffer.load,Nat.lt_of_lt_of_le lt h.room,read]
    | none =>
      have no : ¬ s.read < s.storage.len := by simp [h.len_eq,next_nil c result]
      have check : skip = false := by simpa [LogicalCall.elidable,result] using safe
      exact ⟨.refused,by simp [NativeCall.apply,no,check],by simp [LogicalCall.apply,result,Matches.refused]⟩
  | @nextBack s c h =>
    cases result : c.nextBack with
    | some pair =>
      obtain ⟨x,d⟩ := pair
      obtain ⟨lt,read,post⟩ := h.nextBack result
      have inside : s.storage.len-1 < s.storage.cap := by have := h.room; omega
      refine ⟨.taken s.retreat x,?_,by simpa [LogicalCall.apply,result] using Matches.taken (x := x) post⟩
      simp [NativeCall.apply,lt,Buffer.load,inside,read]
    | none =>
      have no : ¬ s.read < s.storage.len := by simp [h.len_eq,back_nil c result]
      exact ⟨.refused,by simp [NativeCall.apply,no],by simp [LogicalCall.apply,result,Matches.refused]⟩
  | @keep s x c h =>
    cases result : c.keep x with
    | some d =>
      obtain ⟨lt,post⟩ := h.keep result
      have inside : s.kept < s.storage.cap := by have := h.order; have := h.room; omega
      refine ⟨.kept (s.keep x),?_,by simpa [LogicalCall.apply,result] using Matches.kept post⟩
      simp [NativeCall.apply,lt,inside]
    | none =>
      have holes : c.holes = 0 := by simpa [Core.Compaction.keep] using result
      have no : ¬ s.kept < s.read := by simp [h.read_eq,holes]
      have check : skip = false := by simpa [LogicalCall.elidable,result] using safe
      exact ⟨.refused,by simp [NativeCall.apply,no,check],by simp [LogicalCall.apply,result,Matches.refused]⟩
  | @last s c h =>
    cases result : c.kept.back? with
    | some x =>
      obtain ⟨lt,read⟩ := h.last result
      have inside : s.kept-1 < s.storage.cap := by have := h.order; have := h.room; omega
      refine ⟨.borrowed ⟨s.storage,s.kept-1⟩,by simp [NativeCall.apply,lt,inside],?_⟩
      simp only [LogicalCall.apply,result,Option.elim_some]
      exact .borrowed (by simp [Buffer.load,inside,read])
    | none =>
      have no : s.kept = 0 := by
        have absent : c.kept.size ≤ c.kept.size-1 := Array.getElem?_eq_none_iff.mp result
        have := h.kept_eq
        omega
      exact ⟨.refused,by simp [NativeCall.apply,no],by simp [LogicalCall.apply,result,Matches.refused]⟩

end Vive.C.Compaction
