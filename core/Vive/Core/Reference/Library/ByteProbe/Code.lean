-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Model
import Vive.Core.Reference.Library.WordMap.Home
import Vive.Core.Reference.Library.Adapter.Contract

namespace Vive.Core.Reference.Library.ByteProbe
open Machine
inductive Mode where
  | borrow | position
def Mode.choose : Mode → α → α → α
  | .borrow,a,_ => a
  | .position,_,b => b
def Mode.pc (mode : Mode) (i : Nat) := mode.choose 4 5+i
def Mode.source (mode : Mode) : Nat := mode.choose 0 5
def Mode.mask (mode : Mode) : Nat := mode.choose 1 6
def Mode.hash (mode : Mode) : Nat := mode.choose 2 3
def Mode.bucket (mode : Mode) : Nat := mode.choose 7 8
def Mode.index (mode : Mode) : Nat := mode.choose 5 4
def Mode.answer (mode : Mode) : Nat := mode.choose 20 21
def Mode.found (mode : Mode) : Nat := mode.choose 10 23
def Mode.absent (mode : Mode) : Nat := mode.choose 16 24
def Mode.equal (mode : Mode) : List Nat := mode.choose [3,4,10,11] [1,2,10,11]
def Mode.locals (mode : Mode) : Nat := mode.choose 5 8

private def lead (m : Mode) (home : String) : List Instr := match m with
  | .borrow =>
    [.step (.set 6 (.lit 0)) 1 1,.step (.call home [] [1,2,8] []) 2 2,
     .step (.set 5 (.reg 8)) 3 3,.step (.borrowCell 7 0 (.reg 8)) 4 16]
  | .position =>
    [.step (.borrow 5 0 ⟨false,[0]⟩) 1 1,.step (.scalar 6 (.project 0 ⟨false,[1]⟩)) 2 2,
     .step (.call home [] [6,3,7] []) 3 3,.step (.set 4 (.reg 7)) 4 4,.step (.borrowCell 8 5 (.reg 7)) 5 20]

def block (m : Mode) (equal : String) : List Instr :=
  let put (op : Op) (i : Nat) := IR.Instruction.step op (m.pc i) (m.pc i)
  [put (.scalar 9 (.project m.bucket ⟨true,[0]⟩)) 1,
   .step (.cmp .eq (.reg 9) (.reg m.hash)) (m.pc 2) (m.pc 8),
   put (.borrow 10 m.bucket ⟨true,[1]⟩) 3,put (.clear 11) 4,
   .step (.call equal [] m.equal []) m.answer (m.answer+1),
   .step (.cmp .eq (.reg 11) (.lit 0)) (m.pc 7) m.found,.ret true,
   put (.drop 11) 8,put (.drop m.bucket) 9,put (.bin .add 12 (.reg m.index) (.lit 1)) 10,
   put (.bin .band m.index (.reg 12) (.reg m.mask)) 11,
   .step (.borrowCell m.bucket m.source (.reg m.index)) (m.pc 0) m.absent]

private def end_ : Mode → List Instr
  | .borrow =>
    [.step (.set 6 (.lit 1)) 17 17,.ret false,.step (.drop 7) 19 19,.ret false,
     .step (.endLoans [10]) 9 9,.step (.endLoans [10]) 18 18]
  | .position =>
    [.ret false,.step (.drop 8) 25 25,.ret false,.step (.endLoans [5]) 17 17,.step (.endLoans [10]) 10 10,
     .step (.endLoans [10]) 18 18,.step (.endLoans [5,8]) 11 11,.step (.endLoans [5]) 17 17,.step (.endLoans [5]) 19 19]

def code (m : Mode) (home equal : String) := lead m home ++ block m equal ++ end_ m
structure Certificate (K : Type) [WordMap.KeyForm K] (E : CheckedProc → Type) (m : Mode) (p : Checked) (q : CheckedProc) where
  home : Worker p (WordMap.Home.Locates K p)
  equal : Worker p E
  body : Body q (code m home.name equal.name) m.locals

variable {K : Type} [WordMap.KeyForm K] {E : CheckedProc → Type}

theorem Certificate.site (c : Certificate K E m p q) (i : Nat) (h : i<12 := by decide) :
    q.code[m.pc i]?=(block m c.equal.name)[i]? := by
  rw [c.body.site]
  have e : m.pc i=(lead m c.home.name).length+i := by cases m <;>rfl
  rw [e]
  have inside : i<(block m c.equal.name).length := h
  rw [code,List.getElem?_append_left (by rw [List.length_append];omega),
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

def certify? [WordMap.Home.Select K] [DecidableEq Instr]
    (read : ∀ q, Option (E q)) (m : Mode) (p : Checked) (q : CheckedProc) : Option (Certificate K E m p q) := do
  let h ← Worker.find? p q (m.choose 1 2) (WordMap.Home.Select.read? (K:=K) p)
  let e ← Worker.find? p q (m.pc 4) read
  let c ← body? q (code m h.name e.name) m.locals
  return ⟨h,e,c.down⟩

end Vive.Core.Reference.Library.ByteProbe
