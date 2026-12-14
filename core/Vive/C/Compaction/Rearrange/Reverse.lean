-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Rearrange.Loop

namespace Vive.C.Compaction.Rearrange
open Core.Reference.Library.Rearrange (between reversed width divide)
open Core.Reference.Library.Rearrange.Reverse (cost)
variable {w : Worker} {s : State α} {b : Buffer α} {lookup : Lookup}

structure Pair (s : State α) (b : Buffer α) (i j : Nat) : Prop where
  live : ready s b
  left : holds s a1 i
  right : holds s a2 j

theorem Pair.counted (h : Pair s b i j) : Pair (write s s3 b.len) b i j := by
  obtain ⟨x,y,z⟩ := h
  constructor <;> simp [ready,holds,write,s3,a0,a1,a2] at * <;> assumption

private theorem inspect (f : Reverses w e skip) (fact : skip = true → i ≤ j) (input : Pair s b i j) (fit : i < UInt64.size) (bound : j < UInt64.size)
    (tail : Publishes w lookup (if i ≤ j then "L2" else "L13") (write s s3 b.len) ok n t) :
    Publishes w lookup w.entry s ok (n+2) t := by
  have mid : Publishes w lookup "L1" (write s s3 b.len) ok (n+1) t := by
    cases skip
    · exact tail.before f.fetch (through input.counted.left input.counted.right fit bound)
    · rw [if_pos (fact rfl)] at tail
      exact tail.jump f.fetch
  rw [f.entry]
  exact mid.before f.fetch (size input.live)

theorem Reverses.refusesWhen (f : Reverses w e skip) (fact : skip = true → i ≤ j) (input : Pair s b i j) (hi : i < UInt64.size) (hj : j < UInt64.size)
    (len : b.len < UInt64.size) (bad : ¬(i ≤ j ∧ j ≤ b.len)) :
    Publishes w lookup w.entry s false (if i ≤ j then 4 else 3) b := by
  have done_ : Publishes w lookup "L13" (write s s3 b.len) false 1 b := .ret f.fetch input.counted.live
  by_cases le : i ≤ j
  · rw [if_pos le]
    apply inspect (n := 2) f fact input hi hj
    rw [if_pos le]
    have call := through (yes := "L3") (no := "L13") (y_ := s3) input.counted.right (State.here _) hj len
    rw [if_neg (show ¬ j ≤ b.len by omega)] at call
    exact done_.before f.fetch call
  · rw [if_neg le]
    apply inspect (n := 1) f fact input hi hj
    rwa [if_neg le]

theorem Reverses.refuses (f : Reverses w e) (input : Pair s b i j) (hi : i < UInt64.size) (hj : j < UInt64.size)
    (len : b.len < UInt64.size) (bad : ¬(i ≤ j ∧ j ≤ b.len)) :
    Publishes w lookup w.entry s false (if i ≤ j then 4 else 3) b :=
  f.refusesWhen (by simp) input hi hj len bad

def entered (s : State α) (n i j : Nat) := write (write (write s s3 n) s4 i) s5 (j-1)

theorem Pair.entered (h : Pair s b i j) : Registers (entered s b.len i j) b i (j-1) := by
  obtain ⟨x,y,z⟩ := h
  constructor <;> simp [Rearrange.entered,ready,holds,write,s3,s4,s5,a0] at *; assumption

private theorem checked (f : Reverses w e skip) (input : Pair s b i j) (le : i ≤ j) (inside : j ≤ b.len)
    (len : b.len < UInt64.size)
    (tail : Publishes w lookup (if i=j then "L4" else "L5") (write s s3 b.len) true n out) :
    Publishes w lookup w.entry s true (n+4) out := by
  have decide_ := same (yes:="L4") (no:="L5") input.counted.left input.counted.right (by omega) (by omega)
  have next := tail.before (pc:="L3") f.fetch decide_
  have call := through (yes:="L3") (no:="L13") (y_:=s3) input.counted.right (State.here _) (by omega) len
  rw [if_pos inside] at call
  apply inspect f (fun _ => le) input (by omega) (by omega)
  rw [if_pos le]
  exact next.before f.fetch call

private theorem enter (f : Reverses w e skip) (input : Pair s b i j) (lt : i < j) (inside : j ≤ b.len)
    (len : b.len < UInt64.size) (tail : Publishes w lookup "L7" (entered s b.len i j) true n out) :
    Publishes w lookup w.entry s true (n+6) out := by
  have right : holds (write (write s s3 b.len) s4 i) a2 j := by
    simpa [holds,write,s4,a2] using input.counted.right
  apply checked (n:=n+2) f input (by omega) inside len
  rw [if_neg (Nat.ne_of_lt lt)]
  have last := tail.before (pc:="L6") f.fetch (dec right (by omega))
  exact last.before f.fetch (copied input.counted.left)

theorem Reverses.block (f : Reverses w e skip) (pre mid post : List α) (len : b.len < UInt64.size)
    (model : b.Models cap (pre ++ mid ++ post).toArray) (input : Pair s b pre.length (pre.length+mid.length)) :
    ∃ t, Publishes w lookup w.entry s true (cost mid.length+5) t ∧
      t.Models cap (pre ++ mid.reverse ++ post).toArray ∧ Frame pre.length (pre.length+mid.length) b t := by
  have inside : pre.length+mid.length ≤ b.len := by rw [model.size]; simp
  by_cases none_ : mid.length = 0
  · have nil := List.length_eq_zero_iff.mp none_
    subst mid
    refine ⟨b,?_,model,.refl _⟩
    apply checked (n:=1) f input (by simp) inside len
    rw [if_pos (by simp)]
    exact .ret f.fetch input.counted.live
  rw [cost,if_neg none_]
  obtain ⟨t,tail,rest⟩ := f.loop (lookup:=lookup) pre mid post (by omega) model input.entered
  exact ⟨t,enter f input (by omega) inside len tail,rest⟩

theorem Reverses.accepts (f : Reverses w e skip) (input : Pair s b i j)
    (model : b.Models cap xs.toArray) (valid : i ≤ j ∧ j ≤ xs.length) (len : b.len < UInt64.size) :
    ∃ t, Publishes w lookup w.entry s true (cost (j-i)+5) t ∧ t.Models cap (reversed xs i j).toArray ∧ Frame i j b t := by
  let pre := xs.take i
  let mid := between xs i j
  let post := xs.drop j
  have first : pre.length = i := by simp only [pre,List.length_take]; omega
  have last : pre.length + mid.length = j := by rw [first,width xs valid.2]; omega
  have layout : b.Models cap (pre ++ mid ++ post).toArray := by rw [divide xs valid.1]; exact model
  obtain ⟨t,h⟩ := f.block (lookup := lookup) pre mid post len layout (by rw [last,first]; exact input)
  rw [last,first,width xs valid.2] at h
  exact ⟨t,h⟩

end Vive.C.Compaction.Rearrange
