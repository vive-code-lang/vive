-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Loads

namespace ViveProofs.Codes.Lookup

open Vive.Core Reference

variable (k : Kernel p q) {a : Input} {s : Locals}

theorem Kernel.branch (site : q.code[pc]? = some (.step op yes no)) (ok : Prop) [Decidable ok]
    (step_ : runOp a.policy (slots a s) a.mem op = .ok ⟨decide ok,slots a s,a.mem⟩)
    (hit : ok → Ends k a yes s result) (miss : ¬ok → Ends k a no s result) :
    Ends k a pc s result := by
  refine k.test site (decide ok) step_ ?_
  by_cases h : ok
  · simpa only [h,decide_true,↓reduceIte] using hit h
  · simpa only [h,decide_false,Bool.false_eq_true,↓reduceIte] using miss h

theorem Kernel.natLt (site : q.code[pc]? = some (.step (.cmp .lt x y) yes no))
    (hl : left < UInt64.size) (hr : right < UInt64.size)
    (l : readArg (slots a s) x = .ok left.toUInt64) (r : readArg (slots a s) y = .ok right.toUInt64)
    (hit : left < right → Ends k a yes s result) (miss : ¬left < right → Ends k a no s result) :
    Ends k a pc s result := by
  refine k.branch site (left < right) ?_ hit miss
  simp [runOp,l,r,bind,pure,Except.bind,Except.pure,Library.cmp_lt hl hr]

theorem Input.fit (a : Input) (h : i ≤ a.len) : i < UInt64.size := Nat.lt_of_le_of_lt h a.sized

theorem add (x y : Nat) : x.toUInt64 + y.toUInt64 = (x+y).toUInt64 := by simp

structure Interval where
  lo : Nat
  hi : Nat

abbrev Interval.mid (w : Interval) := (w.lo+w.hi)/2

def Locals.interval (s : Locals) (a : Input) (w : Interval) : Locals :=
  ((s.put 2 a.n).put 4 w.lo.toUInt64).put 5 w.hi.toUInt64

def Locals.probing (s : Locals) (a : Input) (w : Interval) := (s.interval a w).put 6 w.mid.toUInt64

def Locals.cursor (s : Locals) (a : Input) (w : Interval) (i : UInt64) := (s.probing a w).put 28 i

structure Branches (k : Kernel p q) (a : Input) (w : Interval) (dest : Ordering → Option UInt64) : Prop where
  left : ∀ s : Locals, Ends k a 78 (s.probing a w) (dest .lt)
  right : ∀ s : Locals, Ends k a 80 (s.probing a w) (dest .gt)
  done_ : ∀ s : Locals, Ends k a 74 (s.probing a w) (dest .eq)

abbrev Input.full (a : Input) (i : Nat) := word ((a.data.drop i).take 8)

/-- An advance of eight octets may pass the start of the final word.
    The last read is positioned so it ends at the edge of the window. -/
def Input.blocks (a : Input) (i : Nat) := pieces (a.data.drop (min i (a.len-8)))

theorem Input.more (a : Input) (can : i < a.len-8) : a.blocks i = a.full i :: a.blocks (i+8) := by
  have len : (a.data.drop i).length = a.len-i := by simp
  have long : ¬(a.data.drop i).length ≤ 8 := by omega
  have filled : (a.data.drop i).length ≠ 0 := by omega
  rw [blocks,Nat.min_eq_left (by omega : i ≤ a.len-8),pieces,if_neg filled,if_neg long,
    List.drop_drop,blocks,len,stride]
  have same : i + min 8 (a.len - i - 8) = min (i+8) (a.len-8) := by omega
  rw [same]

theorem Input.finalBlock (a : Input) (fit : 8 ≤ a.len) (last : a.len-8 ≤ i) :
    a.blocks i = [a.full (a.len-8)] := by
  have len : (a.data.drop (a.len-8)).length = 8 := by rw [List.length_drop,Input.data,contents_length]; change a.len - (a.len-8) = 8; omega
  rw [blocks,Nat.min_eq_right last,pieces,len]
  simp [full,List.take_of_length_le (Nat.le_of_eq len)]

theorem Input.push_next (a : Input) (more_ : i < a.len) :
    word (a.data.take (i+1)) = push (word (a.data.take i)) a.data[i]! := by
  have bound : i < a.data.length := by simpa using more_
  rw [List.take_succ_eq_append_getElem bound, getElem!_pos a.data i bound]
  simp only [word,List.foldl_append,List.foldl_cons,List.foldl_nil]

end ViveProofs.Codes.Lookup
