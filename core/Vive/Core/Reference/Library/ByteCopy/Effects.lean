-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Code

/-! One iteration reads and narrows a byte, inserts it in the
    newly reserved space and advances the logical index. -/
namespace Vive.Core.Reference.Library.ByteCopy

def Mode.counter (k : Mode) := if k=.zero then 5 else 6
def Mode.size (k : Mode) := match k with | .zero => 0 | .buffer => 4 | .vector => 5
def Mode.value (k : Mode) := match k with | .zero => 4 | .buffer => 5 | .vector => 7
def Mode.dst (k : Mode) := if k=.vector then 2 else 1
def Mode.item (k : Mode) := if k=.vector then 4 else 2
def Mode.guard (k : Mode) : Op := .cmp .lt (.reg k.counter) (.reg k.size)
def Mode.fetch (k : Mode) : Op := if k=.zero then .set 4 (.reg 5) else .byteLoad k.value 0 (.reg k.counter) .u8
def Mode.arg_ (k : Mode) : Arg := if k=.zero then .lit 0 else .reg k.value
def Mode.narrow (k : Mode) : Op := .scalar k.item (.octetOfWord k.arg_)
def Mode.insert (k : Mode) : Op := .put k.dst k.item
def Mode.bump (k : Mode) : Op := .bin .add k.counter (.reg k.counter) (.lit 1)
def Mode.cell (k : Mode) (r : Request) (i : Nat) := some (Value.octet (k.bytes r i))
def Mode.fetched (k : Mode) (r : Request) (i : Nat) := k.header r i (k.loaded r i)
def Mode.narrowed (k : Mode) (r : Request) (i : Nat) := k.work r i i (k.loaded r i) (k.cell r i)
def Mode.inserted (k : Mode) (r : Request) (i : Nat) := k.work r i (i+1) (k.loaded r i) none
def Mode.update (k : Mode) (r : Request) (i : Nat) := k.work r i (i+1) (k.last r i) none
def Mode.return_ (k : Mode) (r : Request) (i : Nat) := k.header r (i+1) (k.last r i)

variable {k : Mode} {r : Request} {i : Nat}
local notation "after" => mem k r
local notation "run_" => runOp r.policy
theorem fits (le : i≤r.len) : i<UInt64.size := Nat.lt_of_le_of_lt le r.sized
theorem guard_ (le : i≤r.len) : run_ (k.header r i last) after k.guard =
    .ok ⟨decide (i<r.len),k.header r i last,after⟩ := by
  have a : readArg (k.header r i last) (.reg k.counter)=.ok i.toUInt64 := by cases k <;> rfl
  have b : readArg (k.header r i last) (.reg k.size)=.ok r.len.toUInt64 := by cases k <;> rfl
  simp only [Mode.guard,runOp,a,b,cmp_lt (fits le) r.sized,bind,Except.bind,pure,Except.pure]

private theorem next (h : i<r.len) (byte : k≠.zero) :
    run_ (k.header r i last) after (.byteLoad k.value 0 (.reg k.counter) .u8)=.ok ⟨true,k.fetched r i,after⟩ := by
  have idx : readArg (k.header r i last) (.reg k.counter)=.ok i.toUInt64 := by cases k <;> rfl
  have src : readByteView (k.header r i last) 0=.ok r.view := by cases k <;> first | contradiction | rfl
  have past : ¬i+ByteLayout.u8.bytes>r.view.length := Nat.not_lt.mpr h
  have present : r.view.wordAt after i .u8=(k.bytes r i).toUInt64 := by
    rw [Bytes.load_byte,Mode.bytes,if_neg byte]
    unfold Bytes.byte mem; rw [regions]
  simp only [runOp,src,idx,UInt64.toNat_ofNat_of_lt' (fits (Nat.le_of_lt h)),past,↓reduceIte,present,bind,Except.bind,pure,Except.pure]
  cases k <;> first | contradiction | rfl
theorem fetch (h : i<r.len) : run_ (k.header r i last) after k.fetch=.ok ⟨true,k.fetched r i,after⟩ := by
  unfold Mode.fetch
  split
  · subst k; rfl
  · exact next h (by assumption)
theorem narrow : run_ (k.fetched r i) after k.narrow=.ok ⟨true,k.narrowed r i,after⟩ := by
  have idx : readArg (k.fetched r i) k.arg_=.ok (k.bytes r i).toUInt64 := by cases k <;> rfl
  have valid : (k.bytes r i).toUInt64.toNat<256 := by simpa using (k.bytes r i).toNat_lt
  simp only [Mode.narrow,runOp,scalarResult,idx,valid,↓reduceIte,bind,Except.bind,pure,Except.pure,UInt8.toUInt8_toUInt64]
  cases k <;> rfl
theorem insert (h : i<r.len) : run_ (k.narrowed r i) after k.insert=.ok ⟨true,k.inserted r i,after⟩ := by
  have old : readBuffer (k.narrowed r i) k.dst=.ok (k.capacity r,k.items r i) := by cases k <;> rfl
  have val : liveAt (k.narrowed r i) k.item=.ok (.octet (k.bytes r i)) := by cases k <;> rfl
  have room : ¬(k.items r i).size≥k.capacity r := by rw [Mode.items,extent]; exact Nat.not_le.mpr (Nat.lt_of_lt_of_le h (enough ..))
  have grow : (k.items r i).push (.octet (k.bytes r i))=k.items r (i+1) := (advance ..).symm
  simp only [Mode.insert,runOp,old,val,room,↓reduceIte,grow,bind,Except.bind,pure,Except.pure]
  cases k <;> rfl
theorem clean : run_ (Mode.vector.inserted r i) (mem .vector r) (.drop 7)=.ok ⟨true,Mode.vector.update r i,mem .vector r⟩ := by
  have v : liveAt (Mode.vector.inserted r i) 7=.ok (.word (Mode.vector.bytes r i).toUInt64) := rfl
  simp only [runOp,v,Reference.release,bind,Except.bind,pure,Except.pure]; rfl
theorem bump : run_ (k.update r i) after k.bump=.ok ⟨true,k.return_ r i,after⟩ := by
  have n : readArg (k.update r i) (.reg k.counter)=.ok i.toUInt64 := by cases k <;> rfl
  have one : readArg (k.update r i) (.lit 1)=.ok 1 := rfl
  have eq : IR.Bin.add.eval i.toUInt64 1=(i+1).toUInt64 := by simp [IR.Bin.eval]
  simp only [Mode.bump,runOp,n,one,eq,bind,Except.bind,pure,Except.pure]; cases k <;> rfl

end Vive.Core.Reference.Library.ByteCopy
