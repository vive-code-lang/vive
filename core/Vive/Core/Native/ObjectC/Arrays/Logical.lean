-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Eval

namespace Vive.Core.Native.ObjectC.Arrays
open Reference
variable {s : Slots} {cells next : Subarray Value} {i n : Nat}

inductive Source : Value → Subarray Value → Prop where
  | array : Source (.record fields) fields.toArray.toSubarray
  | ref : Source (.reference (.record fields)) fields.toArray.toSubarray
  | slice (v : Subarray Value) : Source (.slice v.array v.start v.stop) v

theorem roundTrip (v : Subarray α) : v.array.toSubarray v.start v.stop = v := by
  simp [Array.toSubarray,v.start_le_stop,v.stop_le_array_size]

theorem address (xs : Subarray α) (hit : i < xs.size) : xs[i]? = xs.array[xs.start+i]? := by
  have end_ := xs.stop_le_array_size
  have hi : xs.start+i < xs.array.size := by simp only [Subarray.size] at hit; omega
  rw [getElem?_pos xs i hit,getElem?_pos xs.array _ hi]
  rfl

theorem entire (vs : List α) : vs.toArray.toSubarray[i]? = vs[i]? := by
  by_cases inside : i < vs.length
  · rw [address _ (by simpa [Array.toSubarray,Subarray.size] using inside)]
    simp [Array.toSubarray]
  · rw [getElem?_neg _ i (by simpa [Array.toSubarray,Subarray.size] using inside),getElem?_neg vs i inside]

theorem projects (found : Span.project cells i n = some next) :
    i+n ≤ cells.size ∧ next.size = n ∧ ∀ k < n, next[k]? = cells[i+k]? := by
  unfold Span.project at found
  split at found <;> try contradiction
  rename_i fit
  cases Option.some.inj found
  refine ⟨fit,by simp only [Subarray.size]; omega,?_⟩
  intro k h
  rw [address _ (by simp only [Subarray.size]; omega),address cells (by omega)]
  simp [Nat.add_assoc]

def window (s : Slots) (m : Memory) (dst : Nat) : Option (Subarray Value) → Effect
  | some v => ⟨true,s.set! dst (some (.slice v.array v.start v.stop)),m⟩
  | none => ⟨false,s,m⟩

def occurrence (s : Slots) (m : Memory) (dst : Nat) : Option Value → Effect
  | some v => ⟨true,s.set! dst (some (.reference v)),m⟩
  | none => ⟨false,s,m⟩

theorem openReads (source : Source v cells) (use_ : liveAt s src = .ok v)
    (ran : runOp policy s m (.openSlice dst src start count) = .ok out) :
    ∃ a b, readArg s start = .ok a ∧ readArg s count = .ok b := by
  cases source <;> simp only [runOp,use_,bind,Except.bind,pure,Except.pure] at ran
  all_goals
    obtain ⟨a,first,more⟩ := Result.bind_ok ran
    obtain ⟨b,second,_⟩ := Result.bind_ok more
    exact ⟨a,b,first,second⟩

theorem openSlice (source : Source v cells) (use_ : liveAt s src = .ok v) (start_ : readArg s start = .ok a)
    (length : readArg s count = .ok b) :
    runOp policy s m (.openSlice dst src start count) = .ok (window s m dst (Span.project cells a.toNat b.toNat)) := by
  cases got : Span.project cells a.toNat b.toNat <;> cases source <;>
    simp [runOp,use_,start_,length,window,roundTrip,got,bind,Except.bind,pure,Except.pure]

theorem select (source : Source v cells) (use_ : liveAt s src = .ok v) (index_ : readArg s idx = .ok a) :
    runOp policy s m (.borrowCell dst src idx) = .ok (occurrence s m dst cells[a.toNat]?) := by
  cases got : cells[a.toNat]? <;> cases source <;> try simp only [entire] at got
  all_goals simp [runOp,use_,index_,occurrence,roundTrip,got,bind,Except.bind,pure,Except.pure]

end Vive.Core.Native.ObjectC.Arrays
