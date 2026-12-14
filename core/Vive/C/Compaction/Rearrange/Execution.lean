-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Rearrange.Reader
import Vive.C.Compaction.Rearrange.Window
import Vive.C.Compaction.Worker.Actions

/-! A completed range worker publishes its mutable vector argument.
The parameter frame also holds word bounds passed by value. -/
namespace Vive.C.Compaction.Rearrange
open Scalar (Place)
variable {w : Worker} {s u : State α} {b : Buffer α} {x y : UInt64}

def Publishes (w : Worker) (lookup : Lookup) (pc : String) (s : State α) (ok : Bool) (cost : Nat) (b : Buffer α) :=
  ∃ post, w.Completes lookup pc s ⟨ok,post,cost,[]⟩ ∧ post a0 = some (.buffer b)

theorem Publishes.ret (site : w.fetch pc = some (.ret ok)) (live : s a0 = some (.buffer b)) :
    Publishes w lookup pc s ok 1 b := ⟨s,.ret site,live⟩

theorem Publishes.before (run_ : Publishes w lookup label u ok n b) (site : w.fetch pc = some (.test op yes no))
    (action : op.step s yes no = some (.go label u [])) : Publishes w lookup pc s ok (n+1) b := by
  obtain ⟨post,ran,out⟩ := run_
  exact ⟨post,ran.test site action,out⟩

theorem Publishes.jump (run_ : Publishes w lookup label s ok n b) (site : w.fetch pc = some (.jump label)) :
    Publishes w lookup pc s ok (n+1) b := by
  obtain ⟨post,ran,out⟩ := run_
  exact ⟨post,ran.jump site,out⟩

def holds (s : State α) (p : Place) (n : Nat) := s p = some (.word n.toUInt64)
def write (s : State α) (p : Place) (n : Nat) := s.write p (.word n.toUInt64)
def ready (s : State α) (b : Buffer α) := s a0 = some (.buffer b)

theorem size (live : ready s b) :
    (Operation.len dst a0).step s yes no = some (.go yes (write s dst b.len) []) := by
  unfold ready at live
  simp [Operation.step,live,write]

theorem copied (from_ : holds s src i) :
    (Operation.copy dst src).step s yes no = some (.go yes (write s dst i) []) := by
  unfold holds at from_
  simp [Operation.step,from_,write]

theorem read (from_ : holds s src i) : wordValue s (load src) = some i.toUInt64 := by
  unfold holds at from_
  simp [wordValue,load,from_]

def order (op : Scalar.Binary) (i j : Nat) := match op with
  | .lt => i < j
  | .le => i ≤ j
  | .eq => i = j
  | _ => False

instance : Decidable (order op i j) := by unfold order; split <;> infer_instance

theorem compares (left : holds s x_ i) (right : holds s y_ j)
    (hi : i < UInt64.size) (hj : j < UInt64.size) (supported : op ∈ [Scalar.Binary.lt,.le,.eq]) :
    (comparison op x_ y_).step s yes no = some (.go (if order op i j then yes else no) s []) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at supported
  rcases supported with rfl | rfl | rfl <;>
    simp [comparison,Operation.step,read left,read right,Compaction.compare,order,UInt64.lt_iff_toNat_lt,
      UInt64.le_iff_toNat_le,← UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' hi,UInt64.toNat_ofNat_of_lt' hj]

theorem below (left : holds s x_ i) (right : holds s y_ j) (hi : i < UInt64.size) (hj : j < UInt64.size) :
    (comparison .lt x_ y_).step s yes no = some (.go (if i < j then yes else no) s []) :=
  compares left right hi hj (by simp)

theorem through (left : holds s x_ i) (right : holds s y_ j) (hi : i < UInt64.size) (hj : j < UInt64.size) :
    (comparison .le x_ y_).step s yes no = some (.go (if i ≤ j then yes else no) s []) :=
  compares left right hi hj (by simp)

theorem same (left : holds s x_ i) (right : holds s y_ j) (hi : i < UInt64.size) (hj : j < UInt64.size) :
    (comparison .eq x_ y_).step s yes no = some (.go (if i = j then yes else no) s []) :=
  compares left right hi hj (by simp)

theorem dec (from_ : holds s src j) (pos : 0 < j) :
    (decrement src).step s yes no = some (.go yes (write s s5 (j-1)) []) := by
  cases j with
  | zero => contradiction
  | succ j =>
    have literal : wordValue s one = some 1 := rfl
    simp [decrement,Operation.step,read from_,literal,arithmetic,write]

theorem inc (from_ : holds s s4 i) :
    increment.step s yes no = some (.go yes (write s s4 (i+1)) []) := by
  have literal : wordValue s one = some 1 := rfl
  simp [increment,Operation.step,read from_,literal,arithmetic,write]

theorem exchangeAt (live : ready s b) (i_ : holds s s4 i) (j_ : holds s s5 j)
    (hi : i < UInt64.size) (hj : j < UInt64.size) (iok : i < b.len) (jok : j < b.len)
    (left : b.data i = some v) (right : b.data j = some z) :
    (swap e).step s yes no = some (.go yes (s.write a0 (.buffer (swapped b i j v z))) []) := by
  unfold ready at live
  unfold holds at i_ j_
  simp [swap,Operation.step,live,i_,j_,UInt64.toNat_ofNat_of_lt' hi,UInt64.toNat_ofNat_of_lt' hj,iok,jok,left,right]

end Vive.C.Compaction.Rearrange
