-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Requires.Rules

/-! Verify the checked short-write loop against the recorded calls.
    The provider owes a count no greater than the requested extent. -/
namespace Vive.Examples.DurableKV
open Core Reference Provider Requires

def BoundedCount (writer : NativeLeaf) (r : Reply) : Prop :=
  r.leaf = writer → r.ok = true → ∀ v, r.args[2]! = some (.byteView v) →
    ∃ n : UInt64, r.slots[3]! = some (.word n) ∧ n.toNat ≤ v.length

def suffix (v : ByteView) (sent : Nat) : ByteView := ⟨v.region,v.start + sent,v.length - sent⟩

/-- The records give each status, completion count and actual borrowed
    suffix. No response from an unrelated descriptor can fill a gap. -/
inductive Chunks (writer : NativeLeaf) (fd : Value) (v : ByteView) : Nat → List Reply → Prop
  | empty : Chunks writer fd v 0 []
  | next (prior : Chunks writer fd v k log) (matchWrite : r.leaf = writer)
      (success : r.ok = true) (address : r.args[0]! = some fd)
      (bytes : r.args[2]! = some (.byteView (suffix v k)))
      (count : r.slots[3]! = some (.word n)) (live : 0 < n.toNat) (fits : k + n.toNat ≤ v.length) :
      Chunks writer fd v (k + n.toNat) (log ++ [r])

theorem Chunks.fits (done : Chunks writer fd v sent log) : sent ≤ v.length := by
  cases done <;> omega

def reported (r : Reply) : Nat :=
  match r.slots[3]! with
  | some (.word n) => n.toNat
  | _ => 0

theorem Chunks.total (writes : Chunks writer fd view count replies) :
    weight reported replies = count := by
  induction writes with
  | empty => rfl
  | next _ _ _ _ _ result _ _ ih => simp [reported,ih,result]

theorem Chunks.nonempty (writes : Chunks writer fd view count replies) (positive : 0 < count) : replies ≠ [] := by
  intro empty
  have total := writes.total
  simp [empty] at total
  omega

/-- An executable profile for the library's checked write loop.
    Its foreign target is supplied by the linked module. -/
def writeLoop (raw : String) : List Instr := [
  .step (.set 4 (.lit 0)) 1 1, .step (.len 5 2) 2 2,
  .step (.cmp .lt (.reg 4) (.reg 5)) 3 15, .step (.len 6 2) 4 4,
  .step (.cmp .le (.reg 4) (.reg 6)) 5 16, .step (.bin .sub 7 (.reg 6) (.reg 4)) 6 6,
  .step (.openWindow ⟨8,2,.reg 4,.reg 7,none⟩) 7 16, .step (.clear 9) 8 8,
  .step (.call raw [] [0,1,8,9,3] []) 18 19, .ret false,
  .step (.cmp .eq (.reg 9) (.lit 0)) 11 13, .step (.set 3 (.lit 5)) 12 12, .ret false,
  .step (.bin .add 4 (.reg 4) (.reg 9)) 14 14, .jump 1, .ret true,
  .step (.set 3 (.lit 22)) 17 17, .ret false,
  .step (.endLoans [8]) 10 10, .step (.endLoans [8]) 9 9]

abbrev WriteBody (p : Checked) (name raw : String) := Body p name (writeLoop raw) 6

namespace Loop

structure Header (fd : Value) (v : ByteView) (s : Slots) : Prop where
  size : 9 < s.size
  descriptor : s[0]! = some fd
  input : s[2]! = some (.byteView v)

structure Cursor (fd : Value) (v : ByteView) (s : Slots) (k : Nat) extends Header fd v s where
  copied : s[4]! = some (.word k.toUInt64)

theorem write_at {s : Slots} (fits : i < s.size) (x : Option Value) : (s.set! i x)[i]! = x := by
  simp [CallInventory.value_eq_join,fits]

theorem other {s : Slots} {x : Option Value} (h : i ≠ j) : (s.set! i x)[j]! = s[j]! := by
  simp [CallInventory.value_eq_join,h]

theorem Header.advance (h : Header fd v s) (k : Nat) : Cursor fd v (s.set! 4 (some (.word k.toUInt64))) k := by
  have := h.size
  refine ⟨⟨by simpa, ?_, ?_⟩,write_at (by omega) _⟩ <;>
    simp (disch := omega) only [other,h.descriptor,h.input]

theorem Cursor.update (c : Cursor fd v s k) (i : Nat) (aux : 5 ≤ i) (x) : Cursor fd v (s.set! i x) k := by
  refine ⟨⟨by simpa using c.size, ?_, ?_⟩, ?_⟩ <;>
    simp (disch := omega) only [other, c.descriptor,c.input,c.copied]

def ready (writer : NativeLeaf) (fd : Value) (v : ByteView) (s : Slots) (log : List Reply) (extra : Nat → Prop) :=
  ∃ k, Cursor fd v s k ∧ Chunks writer fd v k log ∧ extra k

def got (writer : NativeLeaf) (fd : Value) (v : ByteView) (s : Slots) (log : List Reply) (progress : UInt64 → Prop) :=
  ∃ k n, Cursor fd v s k ∧ s[9]! = some (.word n) ∧ (progress n → Chunks writer fd v (k+n.toNat) log)

def invariant (writer : NativeLeaf) (fd : Value) (v : ByteView) : Assertion := fun pc s log =>
  match pc with
  | 0 => Header fd v s ∧ log = []
  | 1 | 14 => ready writer fd v s log fun _ => True
  | 2 => ready writer fd v s log fun _ => s[5]! = some (.word v.length.toUInt64)
  | 3 => ready writer fd v s log fun k => k < v.length
  | 4 | 5 => ready writer fd v s log fun k => k < v.length ∧ s[6]! = some (.word v.length.toUInt64)
  | 6 => ready writer fd v s log fun k => k < v.length ∧ s[7]! = some (.word (v.length-k).toUInt64)
  | 7 | 8 => ready writer fd v s log fun k => s[8]! = some (.byteView (suffix v k))
  | 10 | 18 => got writer fd v s log (· ≠ 0)
  | 13 => got writer fd v s log fun _ => True
  | 15 => Chunks writer fd v v.length log
  | _ => True

theorem live {s : Slots} (hit : s[i]! = some v) : liveAt s i = .ok v := by
  simp only [liveAt,← CallInventory.value_eq_join,hit]

theorem word {s : Slots} (hit : s[i]! = some (.word v)) : readArg s (.reg i) = .ok v := by
  simp [readArg,live hit,bind,Except.bind,pure,Except.pure]

theorem nat (h : n < 2^64) : n.toUInt64.toNat = n := by
  simp only [Nat.toUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt h]

end Loop
end Vive.Examples.DurableKV
