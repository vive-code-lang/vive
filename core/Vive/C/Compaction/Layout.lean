-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Steps

/-! Counts in vv_buffer and vv_compact are size_t. At a successful
transfer each intermediate fits that unsigned type. The addressed byte
interval is inside the supplied backing allocation. -/
namespace Vive.C.Compaction

structure Layout where
  bits : Nat
  stride : Nat

def Layout.encode (l : Layout) (n : Nat) := n % 2^l.bits

def Layout.sub (l : Layout) (n k : Nat) := l.encode (n + 2^l.bits - k)

structure Layout.Fits (l : Layout) (cap : Nat) : Prop where
  positive : 0 < l.stride
  size : cap * l.stride < 2^l.bits

structure Layout.Access (l : Layout) (cap index : Nat) : Prop where
  range : index < cap
  backed : index * l.stride + l.stride ≤ cap * l.stride
  offset : l.encode (index * l.stride) = index * l.stride

variable {l : Layout}

theorem Layout.Fits.count (h : l.Fits cap) (ok : i ≤ cap) : l.encode i = i := by
  have many := Nat.mul_le_mul_left cap h.positive
  have max_ := h.size
  apply Nat.mod_eq_of_lt
  omega

theorem Layout.Fits.diff (h : l.Fits cap) (ok : n ≤ cap) (sub : k ≤ n) : l.sub n k = n-k := by
  have := Nat.two_pow_pos l.bits
  have same : n + 2^l.bits - k = n-k + 2^l.bits := by omega
  simp only [Layout.sub,Layout.encode,same,Nat.add_mod_right]
  exact h.count (by omega)

theorem Layout.Fits.access (h : l.Fits cap) (ok : i < cap) : l.Access cap i := by
  have size := h.size
  have next := Nat.mul_le_mul_right l.stride ok
  rw [Nat.succ_mul] at next
  exact ⟨ok,next,Nat.mod_eq_of_lt (by omega)⟩

def NativeCall.Sized (l : Layout) (cap : Nat) : NativeCall α → Prop
  | .start _ n => l.encode n = n
  | .stop s => l.sub s.read s.kept = s.read-s.kept ∧
      l.sub s.storage.len (s.read-s.kept) = s.close.len ∧ l.encode s.kept = s.kept
  | .next s => l.Access cap s.read ∧ l.encode (s.read+1) = s.advance.read
  | .nextBack s => l.Access cap (s.storage.len-1) ∧ l.sub s.storage.len 1 = s.retreat.storage.len
  | .keep s x => l.Access cap s.kept ∧ l.encode (s.kept+1) = (s.keep x).kept
  | .last s => l.Access cap (s.kept-1) ∧ l.sub s.kept 1 = s.kept-1

theorem Arguments.sized (h : Arguments cap inp call) (success : call.apply.success) (fit : l.Fits cap) :
    inp.Sized l cap := by
  cases h with
  | @start b n xs h =>
    simp only [LogicalCall.apply] at success
    split at success <;> try contradiction
    exact fit.count (by have := h.size; have := h.room; have := h.cap_eq; omega)
  | stop h =>
    have ord := h.order
    exact ⟨fit.diff (by omega) (by omega),fit.diff (by omega) (by omega),fit.count (by omega)⟩
  | @next s c h =>
    cases got : c.next with
    | none => simp [LogicalCall.apply,got,Reply.success] at success
    | some pair =>
      obtain ⟨x,d⟩ := pair
      have lt := (h.next got).1
      have ord := h.order
      exact ⟨fit.access (by omega),fit.count (by omega)⟩
  | @nextBack s c h =>
    cases got : c.nextBack with
    | none => simp [LogicalCall.apply,got,Reply.success] at success
    | some pair =>
      obtain ⟨x,d⟩ := pair
      have lt := (h.nextBack got).1
      have ord := h.order
      exact ⟨fit.access (by omega),fit.diff (by omega) (by omega)⟩
  | @keep s x c h =>
    cases got : c.keep x with
    | none => simp [LogicalCall.apply,got,Reply.success] at success
    | some d =>
      have lt := (h.keep got).1
      have ord := h.order
      exact ⟨fit.access (by omega),fit.count (by omega)⟩
  | @last s c h =>
    cases got : c.kept.back? with
    | none => simp [LogicalCall.apply,got,Reply.success] at success
    | some x =>
      have lt := (h.last got).1
      have ord := h.order
      exact ⟨fit.access (by omega),fit.diff (by omega) (by omega)⟩

def NativeCall.base : NativeCall α → Nat
  | .start b _ => b.base
  | .stop s | .next s | .nextBack s | .keep s _ | .last s => s.storage.base

def NativeReply.base : NativeReply α → Option Nat
  | .refused => none
  | .opened s | .taken s _ | .kept s => some s.storage.base
  | .closed b => some b.base
  | .borrowed p => some p.storage.base

theorem same_base {inp : NativeCall α} (ran : inp.apply skip = some out) (success : out.success) :
    out.base = some inp.base := by
  cases inp <;> simp only [NativeCall.apply] at ran
  all_goals repeat' first
    | split at ran
    | solve | cases ran <;> first | contradiction | rfl
    | solve | obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp ran; rfl

end Vive.C.Compaction
