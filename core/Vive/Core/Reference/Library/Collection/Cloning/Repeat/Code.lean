-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Repeat.Model
import Vive.Core.Reference.Library.Call

/-! The two loops share an allocation and carry two indices.
    At each element the selected code borrows the original
    through the source descriptor and puts its projected word. -/
namespace Vive.Core.Reference.Library.Collection

namespace Cloning
namespace Repeat

def load : Op := .scalar 4 (.project 3 ⟨true,[]⟩)
def add_ (i : Nat) : Op := .bin .add i (.reg i) (.lit 1)
def code : List Instr := [
  .step (.len 5 0) 1 1,.step (.bin .mulHi 6 (.reg 5) (.reg 1)) 2 2,
  .step (.cmp .eq (.reg 6) (.lit 0)) 3 18,.step (.bin .mul 7 (.reg 5) (.reg 1)) 4 4,
  .step (.init 2 (.reg 7)) 5 18,.step (.cmp .eq (.reg 7) (.lit 0)) 16 6,
  .step (.set 8 (.lit 0)) 7 7,.step (.set 9 (.lit 0)) 8 8,
  .step (.borrowCell 3 0 (.reg 9)) 9 17,.step load 10 10,
  .step (.drop 3) 11 11,.step (.put 2 4) 12 17,.step (add_ 9) 13 13,
  .step (.cmp .le (.reg 5) (.reg 9)) 14 8,.step (add_ 8) 15 15,
  .step (.cmp .le (.reg 1) (.reg 8)) 16 7,.ret true,.step (.drop 2) 18 18,.ret false]
abbrev Shape (q : CheckedProc) := Body q code 7
namespace Request
variable (r : Request)
def word_ (n : Nat) := word n.toUInt64
def slots (dest ref_ cell width high total round pos : Option Value) :=
  #[r.arg,word r.copies,dest,ref_,cell,width,high,total,round,pos]
def before (w h t dst : Option Value) := r.slots dst none none w h t none none
def active (n j : Nat) (round pos : Option Value) (ref_ cell : Option Value := none) :=
  r.slots (r.seed n j) ref_ cell (word_ r.width) (word r.high) (word_ r.total) round pos
def outer (n : Nat) (pos : Option Value) := r.active n 0 (word_ n) pos
def inner (n i : Nat) (ref_ cell : Option Value := none) := r.active n i (word_ n) (word_ i) ref_ cell
def wrote (n i : Nat) := r.active n (i+1) (word_ n) (word_ i)
def nextOuter (n : Nat) := r.outer (n+1) (word_ r.width)
def beforeInit := r.before (word_ r.width) (word r.high) (word_ r.total) none
def start := r.active 0 0 none none
end Request
open Request
variable {r : Request} {n i : Nat}
local notation "op" => runOp r.policy
local notation "m" => r.after
theorem take (h : i<r.width) :
    op (r.inner n i) m (.borrowCell 3 0 (.reg 9))=.ok ⟨true,r.inner n i (Value.reference r.data[i]),m⟩ := by
  have src : liveAt (r.inner n i) 0=.ok (held false (Store.raw (f:=.slice) r.data)) := rfl
  have pos : readArg (r.inner n i) (.reg 9)=.ok i.toUInt64 := rfl
  rw [borrow (k:=.slice) (d:=r.data) (share:=false) rfl src pos,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h r.fits)]
  change borrowed _ _ _ (r.data[i]?)=_
  rw [getElem?_pos r.data i h]; rfl
theorem copy (h : i<r.width) :
    op (r.inner n i (Value.reference r.data[i])) m load=.ok ⟨true,r.inner n i (Value.reference r.data[i]) (some r.data[i]),m⟩ := by
  obtain ⟨w,eq⟩ := r.words i h
  rw [eq];rfl
theorem release_ (v : Value) :
    op (r.inner n i (Value.reference v) v) m (.drop 3)=.ok ⟨true,r.inner n i none v,m⟩ := by
  have x : liveAt (r.inner n i (Value.reference v) v) 3=.ok (.reference v) := rfl
  simp only [runOp,x,Reference.release,bind,Except.bind,pure,Except.pure]; rfl
theorem append_ (j : n<r.times) (h : i<r.width) :
    op (r.inner n i none (some r.data[i])) m (.put 2 4)=.ok ⟨true,r.wrote n i,m⟩ := by
  let s := r.inner n i none (some r.data[i])
  have buf : readBuffer s 2=.ok (r.total,r.cells n i) := rfl
  have val : liveAt s 4=.ok r.data[i] := rfl
  have free : ¬(r.cells n i).size≥r.total := Nat.not_le.mpr (r.room j h)
  change op s _ _=_
  simp only [runOp,buf,val,free,↓reduceIte,←r.next h,bind,Except.bind,pure,Except.pure];rfl
private theorem inc (w : Nat) (a : readArg s (.reg k)=.ok w.toUInt64) :
    op s m (add_ k)=.ok ⟨true,s.set! k (word_ (w+1)),m⟩ := by
  have one : readArg s (.lit 1)=.ok 1 := rfl
  have eq : IR.Bin.add.eval w.toUInt64 1=(w+1).toUInt64 := by simp [IR.Bin.eval]
  simp only [runOp,add_,a,one,eq,bind,Except.bind,pure,Except.pure];rfl
theorem advance : op (r.wrote n i) m (add_ 9)=.ok ⟨true,r.inner n (i+1),m⟩ := inc i rfl
theorem bump : op (r.inner n r.width) m (add_ 8)=.ok ⟨true,r.nextOuter n,m⟩ := by
  have ix : readArg (r.inner n r.width) (.reg 8)=.ok n.toUInt64 := rfl
  rw [inc n ix]
  simp only [inner,active,nextOuter,outer,Request.seed,r.nextRow];rfl
private theorem compare_ (ha : a<2^64) (hb : b<2^64) (x : readArg s (.reg u)=.ok a.toUInt64)
    (y : readArg s (.reg v)=.ok b.toUInt64) :
    op s m (.cmp .le (.reg u) (.reg v))=.ok ⟨decide (a≤b),s,m⟩ := by
  simp only [runOp,x,y,cmp_le ha hb,bind,Except.bind,pure,Except.pure]
theorem endRow (h : i≤r.width) : op (r.inner n i) m (.cmp .le (.reg 5) (.reg 9))=.ok ⟨decide (r.width≤i),r.inner n i,m⟩ :=
  compare_ r.fits (Nat.lt_of_le_of_lt h r.fits) rfl rfl
theorem completed (h : n<r.times) :
    op (r.nextOuter n) m (.cmp .le (.reg 1) (.reg 8))=.ok ⟨decide (r.times≤n+1),r.nextOuter n,m⟩ := by
  have a : readArg (r.nextOuter n) (.reg 1)=.ok r.times.toUInt64 := by simp [times]; rfl
  exact compare_ r.copies.toNat_lt (Nat.lt_of_le_of_lt h r.copies.toNat_lt) a rfl
end Repeat
end Cloning

end Vive.Core.Reference.Library.Collection
