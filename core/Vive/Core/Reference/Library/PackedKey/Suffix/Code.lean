-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Extent

/-! The selected workers expand the same short-packet reader. Only the
    source register, its scratch area, and the two boundaries move. -/
namespace Vive.Core.Reference.Library.PackedKey.Suffix
open Machine
inductive Layout where
  | digest | compare | store | ordinal

def Layout.src : Layout → Nat
  | .digest | .ordinal => 0
  | .compare => 1
  | .store => 4
def Layout.pc (l : Layout) (i : Nat) := (match l with | .digest => 19 | .compare => 23 | .store => 17 | .ordinal => 5) + i
def Layout.slot (l : Layout) (i : Nat) := (match l with | .ordinal => 2 | .compare => 14 | _ => 13) + i
def Layout.fail (l : Layout) (i : Nat) := match l with
  | .digest => 61
  | .compare => 62
  | .store => 58+i
  | .ordinal => 56

def Layout.put (l : Layout) (op : Op) (i : Nat) := IR.Instruction.step op (l.pc i) (l.pc i)
def Layout.load (l : Layout) (site idx : Nat) (addr : Arg) (fmt : ByteLayout) (i : Nat) : Instr :=
  IR.Instruction.step (.byteLoad (l.slot idx) l.src addr fmt) (l.pc i) (l.fail site)

inductive Step where
  | half | full
def Step.offset : Step → Nat | .half => 7 | .full => 14
def Step.load : Step → Nat | .half => 2 | .full => 4
def Step.pc : Step → Nat | .half => 8 | .full => 17
def Step.layout : Step → ByteLayout | .half => .u16be | .full => .u32be
def Step.width (b : Step) := b.layout.bytes

def Step.block (b : Step) (l : Layout) : List Instr :=
  let r := l.slot
  let pc := l.pc
  let put := l.put
  let load := l.load
  let k := b.offset
  let i := b.pc
  let size := b.width.toUInt64
  let fmt := b.layout
  [put (.len (r k) l.src) (i+1),
   .step (.cmp .le (.lit size) (.reg (r k))) (pc (i+2)) (pc (i+9)),
   put (.len (r (k+2)) l.src) (i+3),
   put (.bin .sub (r (k+1)) (.reg (r (k+2))) (.lit size)) (i+4),
   load b.load (k+3) (.lit 0) fmt (i+5),
   put (.bin .mul (r (k+4)) (.lit 8) (.reg (r (k+1)))) (i+6),
   put (.bin .shl (r (k+5)) (.reg (r (k+3))) (.reg (r (k+4)))) (i+7),
   load (b.load+1) (k+6) (.reg (r (k+1))) fmt (i+8),
   put (.bin .bor (r 2) (.reg (r (k+5))) (.reg (r (k+6)))) (i+9)]

def lead (l : Layout) : List Instr :=
  let r := l.slot
  let pc := l.pc
  let put := l.put
  let load := l.load
  [put (.set (r 3) (.reg (r 0))) 1,
   put (.len (r 4) l.src) 2,
   .step (.cmp .le (.lit 8) (.reg (r 4))) (pc 3) (pc 7),
   put (.len (r 5) l.src) 4,
   put (.bin .sub (r 6) (.reg (r 5)) (.lit 8)) 5,
   load 0 2 (.reg (r 6)) .u64be 6,.jump (pc 26),load 1 2 (.lit 0) .u8 8]

def end_ (l : Layout) : List Instr :=
  let r := l.slot
  let put := l.put
  [put (.bin .sub (r 21) (.lit 8) (.reg (r 0))) 27,
   put (.bin .mul (r 22) (.reg (r 21)) (.lit 8)) 28,
   put (.bin .shl (r 2) (.reg (r 2)) (.reg (r 22))) 29]

def block (l : Layout) := lead l ++ Step.half.block l ++ Step.full.block l ++ end_ l

def Bound (l : Layout) (q : CheckedProc) := ∀ i<29,q.code[l.pc i]?=(block l)[i]?

theorem middle (a b c : List Instr) (i : Nat) (lt : i<b.length) :
    ((a++b)++c)[a.length+i]?=b[i]? := by
  rw [List.getElem?_append_left (by rw [List.length_append];omega),List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem Bound.step (h : Bound l q) (b : Step) (i : Nat) (lt : i<9) :
    q.code[l.pc (b.pc+i)]?=(b.block l)[i]? := by
  rw [h _ (by cases b <;>simp [Step.pc] <;>omega)]
  cases b
  · exact middle (lead l) (Step.half.block l) (Step.full.block l ++ end_ l) i lt
  · exact middle (lead l ++ Step.half.block l) (Step.full.block l) (end_ l) i lt

structure Pair where
  size : Option Value := none
  start : Option Value := none
  length : Option Value := none
  hi : Option Value := none
  shift : Option Value := none
  front : Option Value := none
  lo : Option Value := none
def Pair.slots (a : Pair) := [a.size,a.start,a.length,a.hi,a.shift,a.front,a.lo]
structure State where
  count : Option Value := none
  size : Option Value := none
  len : Option Value := none
  start : Option Value := none
  half : Pair := {}
  full : Pair := {}
  pad : Option Value := none
  shift : Option Value := none

def State.slots (s : State) :=
  [s.count,s.size,s.len,s.start] ++ s.half.slots ++ s.full.slots ++ [s.pad,s.shift]

structure Area (r : Query) where
  layout : Layout
  keep : Slots
def Area.fill (a : Area r) (out : Option Value) (s : State := {}) : Slots :=
  let k := a.keep
  let front := [k[0]!,k[1]!,k[2]!,k[3]!]
  let tail_ := [k[4]!,k[5]!,k[6]!,k[7]!,k[8]!,k[9]!,k[10]!,k[11]!,
    word (r.len%8).toUInt64,word r.len.toUInt64,out] ++ s.slots
  let v := Bytes.view r.view
  match a.layout with
  | .digest => (v :: front ++ tail_).toArray
  | .compare => (k[12]! :: v :: front ++ tail_ ++ [none,none,none,none,none]).toArray
  | .ordinal => ([v,none,word (r.len%8).toUInt64,none,out] ++ s.slots ++ List.replicate 11 none).toArray
  | .store => (front ++ v :: tail_ ++ [none,none,none,k[12]!,k[13]!]).toArray

def Runs (p : Checked) (r : Query) (q : CheckedProc) (x : Area r) (n i : Nat) (v : Option Value)
    (s : State) (dst : Slots) :=
  Returns p r.policy n ⟨q,x.layout.pc i,x.fill v s⟩ r.mem true dst r.mem

end Vive.Core.Reference.Library.PackedKey.Suffix
