-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Body
import Vive.Core.IR.Integer.Encoding
import Vive.Core.Reference.Library.ByteCopy.Append.Model

/-! Both byte extensions run the same loop after establishing room
    for the complete view. Only the entry and the local positions vary. -/
namespace Vive.Core.Reference.Library.ByteCopy.Append

def cast : IntOp := ⟨.cast,IntDomain.word.rep,.octet⟩
def convert (dst src : Nat) : Op := .scalar dst (.integer cast (.reg src) (.lit 0))

private theorem narrow (n : UInt8) : cast.eval n.toUInt64 0 = some n.toUInt64 := by
  have less : (n.toUInt64.toNat : Int) < 256 := by
    have lt := n.toNat_lt
    simp at *
    omega
  let x : Int := n.toUInt64.toNat
  have bounds : 0 ≤ x ∧ x ≤ 255 := by unfold x; omega
  have word : intWord x = n.toUInt64 := by
    apply UInt64.toNat_inj.mp
    have := intWord_mod x
    unfold x at *
    omega
  have wide : IntDomain.word.rep.decode n.toUInt64 = x := by
    rw [←word,IntRep.decode_intWord]
    change 0 ≤ x ∧ x ≤ 2^64-1
    omega
  have byte : IntDomain.octet.rep.decode (intWord x) = x := IntRep.decode_intWord _ x bounds
  have contained : IntDomain.octet.contains x := by
    change (decide (0 ≤ x) && decide (x ≤ 255))=true
    simp [bounds.1,bounds.2]
  unfold IntOp.eval cast
  simp only [wide,contained,byte]
  simp [word,show (IntFn.cast == .div)=false from rfl,show (IntFn.cast == .rem)=false from rfl]

theorem converted (b : UInt8) (h : liveAt s src = .ok (.word b.toUInt64)) :
    runOp policy s m (convert dst src) = .ok ⟨true,s.set! dst (some (.octet b)),m⟩ := by
  have type_ : cast.dst = .octet := rfl
  simp [convert,runOp,scalarResult,readInteger,h,narrow,integerValue,type_,bind,Except.bind,pure,Except.pure]

def enter (reserved : Bool) := if reserved then 5 else 2
def width (reserved : Bool) := enter reserved+1
def data (reserved : Bool) := enter reserved+2
def index (reserved : Bool) := enter reserved+3
def cell (reserved : Bool) := enter reserved+4

def prelude (reserved : Bool) (reserve : String) : List Instr :=
  if reserved then [.step (.len 2 1) 1 1,.step (.capacity 3 0) 2 2,.step (.len 4 0) 3 3,
    .step (.bin .sub 5 (.reg 3) (.reg 4)) 4 4,.step (.cmp .le (.reg 2) (.reg 5)) 5 14]
  else [.step (.len 2 1) 1 1,.step (.call reserve [] [0,2] []) 2 11]

def loop (k : Bool) : List Instr :=
  let i := enter k
  [.step (.len (width k) 1) (i+1) (i+1),.step (.set (index k) (.lit 0)) (i+2) (i+2),
   .step (.cmp .lt (.reg (index k)) (.reg (width k))) (i+3) (i+8),
   .step (.byteLoad (data k) 1 (.reg (index k)) .u8) (i+4) (i+9),
   .step (convert (cell k) (data k)) (i+5) (i+9),.step (.put 0 (cell k)) (i+6) (i+9),
   .step (.bin .add (index k) (.reg (index k)) (.lit 1)) (i+7) (i+7),
   .jump (i+2),.ret true,.ret false]

abbrev Shape (q : CheckedProc) (k : Bool) (name := "") := Body q (prelude k name ++ loop k) (index k)
theorem Shape.here (b : Shape q k name) (i : Nat) : q.code[enter k+i]? = (loop k)[i]? := by
  have pc : (prelude k name).length=enter k := by cases k <;> rfl
  rw [b.site,List.getElem?_append_right (by omega),pc,Nat.add_sub_cancel_left]

def slots (k : Bool) (r : Request) (xs : Array Value) (count last next item : Option Value) : Slots :=
  let buffer := some (Value.buffer (r.room k).cap xs)
  let src := Bytes.view r.view
  let n := word r.n.toUInt64
  if k then #[buffer,src,n,word r.cap.toUInt64,word r.live.size.toUInt64,word (r.cap-r.live.size).toUInt64,
    count,last,next,item]
  else #[buffer,src,n,count,last,next,item]

def ready (k : Bool) (r : Request) := slots k r r.live none none none none
def step_ (k : Bool) (r : Request) (n i : Nat) (last : Option Value) (item : Option Value := none) :=
  slots k r (r.items n) (word r.n.toUInt64) last (word i.toUInt64) item
abbrev header (k : Bool) (r : Request) (i : Nat) (last : Option Value) := step_ k r i i last
def loaded (r : Request) (i : Nat) := word (r.byte i).toUInt64
abbrev run_ (k : Bool) (r : Request) (s : Slots) (op : Op) := runOp r.policy s (r.room k).mem op
end Vive.Core.Reference.Library.ByteCopy.Append
