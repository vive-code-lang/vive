-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Owners.Cursor

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

namespace Scalar.Equal

def wordCode : List Instr :=
  [.step (.scalar 3 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.scalar 4 (.project 1 ⟨true,[]⟩)) 2 2,
   .step (.select .eq 2 (.reg 3) (.reg 4) (.lit 1) (.lit 0)) 3 3,
   .ret true]

def integerCode (r : IntRep) : List Instr :=
  [.step (.scalar 3 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.scalar 4 (.integer (Keys.Integer.convert r) (.reg 3) (.lit 0))) 2 2,
   .step (.scalar 3 (.project 1 ⟨true,[]⟩)) 3 3,
   .step (.scalar 5 (.integer (Keys.Integer.convert r) (.reg 3) (.lit 0))) 4 4,
   .step (.select .eq 2 (.reg 4) (.reg 5) (.lit 1) (.lit 0)) 5 5,
   .ret true]

def octetCode (name : String) : List Instr :=
  [.step (.scalar 3 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.scalar 4 (.project 1 ⟨true,[]⟩)) 2 2,
   .step (.scalar 5 (.wordOfOctet 3)) 3 3,
   .step (.scalar 6 (.wordOfOctet 4)) 4 4,
   .step (.call name [] [5, 6] []) 5 7,
   .step (.set 2 (.lit 1)) 6 6,
   .ret true,
   .step (.set 2 (.lit 0)) 8 8,
   .ret true]

def widenedCode : List Instr :=
  [.step (.cmp .eq (.reg 0) (.reg 1)) 1 2,
   .ret true,
   .ret false]

private def post (a : Atom) (x y : Value) (m : Memory) : Post := fun ok fields t =>
  ok = true ∧ fields = pair x y (bit (a.bits x == a.bits y)) ∧ t = m

private theorem equal {a : Atom} (out : Produces p pol (Machine.frame q (pair x y 1)) m (post a x y m)) :
    ∃ fuel r, Returns p pol fuel (Machine.frame q (pair x y 1)) m true (pair x y r) m ∧
      Answer .equality (.atom a) x y r := by
  obtain ⟨fuel,_,_,_,ran,rfl,rfl,rfl⟩ := out
  exact ⟨fuel,_,ran,by simp only [Answer,Plan.same,bit,beq_iff_eq,Atom.bits_eq]⟩

private theorem select (site : q.code[pc]? = some (.step (.select .eq dst (.reg a) (.reg b) (.lit 1) (.lit 0)) yes no))
    (x y : UInt64) (left : readArg (packed n s) (.reg a) = .ok x) (right : readArg (packed n s) (.reg b) = .ok y)
    (next : At p pol q n yes m (Bank.put s dst (bit (x == y))) P) : At p pol q n pc m s P := by
  refine At.write site dst (bit (x == y)) ?_ next
  have read (i) : readArg (packed n s) (.lit i) = .ok i := rfl
  by_cases eq : x = y <;> simp [runOp,left,right,read,IR.Cmp.eval,bit,eq,bind,pure,Except.bind,Except.pure,
    Keys.packed_set,-Array.set!_eq_setIfInBounds]

theorem words (body : Body q wordCode 2) : Related .equality p q (.atom .word) := by
  rintro pol m _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  let x := Value.word a
  let y := Value.word b
  apply equal
  refine Produces.start body (n := 5) (s := Words.bank x y 1) ?_ rfl
  refine At.write (body.site 0) 3 a rfl ?_
  refine At.write (body.site 1) 4 b rfl ?_
  refine select (body.site 2) a b rfl rfl ?_
  exact At.finish (body.site 3) (pair x y (bit (a == b))) rfl ⟨rfl,rfl,rfl⟩

theorem integer (body : Body q (integerCode r) 3) : Related .equality p q (.atom (.integer r)) := by
  intro pol m x y left right
  let a := Keys.Integer.bits r x
  let b := Keys.Integer.bits r y
  apply equal
  let s := Words.bank x y 1
  refine Produces.start body (n := 6) (s := s) ?_ rfl
  refine At.advance (body.site 0) (ok := true) (t := s.set 3 (some x)) (after := m) rfl ?_
  refine Keys.Integer.readBits (body.site 1) x left rfl rfl ?_
  refine At.advance (body.site 2) (ok := true) (t := (s.put 4 a).set 3 (some y)) (after := m) rfl ?_
  refine Keys.Integer.readBits (body.site 3) y right rfl rfl ?_
  refine select (body.site 4) a b rfl rfl ?_
  exact At.finish (body.site 5) (pair x y (bit (a == b))) rfl ⟨rfl,rfl,rfl⟩

private def wide (a b : UInt64) := #[word a,word b]

private theorem widened (body : Body q widenedCode 0) (a b : UInt64) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (wide a b)) m (a == b) (wide a b) m := by
  let args := wide a b
  have out : Produces p pol (Machine.frame q args) m
      (fun ok fields t => ok = (a == b) ∧ fields = args ∧ t = m) := by
    refine Produces.start body (n := 2) (s := (Bank.empty.put 0 a).put 1 b) ?_ rfl
    refine Owner.cmp (body.site 0) a b rfl ?_ ?_
    · intro eq
      exact At.finish (body.site 1) args rfl ⟨by simp [eq],rfl,rfl⟩
    · intro ne
      exact At.finish (body.site 2) args rfl ⟨by simp [ne],rfl,rfl⟩
  obtain ⟨fuel,_,_,_,ran,rfl,rfl,rfl⟩ := out
  exact ⟨fuel,ran⟩

theorem octet (t : Target p) (callee : Body t.proc widenedCode 0) (body : Body q (octetCode t.name) 4) :
    Related .equality p q (.atom .octet) := by
  rintro pol m _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  let x := Value.octet i
  let y := Value.octet j
  let a := i.toUInt64
  let b := j.toUInt64
  let s := Words.bank x y 1
  apply equal
  refine Produces.start body (n := 7) (s := s) ?_ rfl
  refine At.advance (body.site 0) (ok := true) (t := s.set 3 (some x)) (after := m) rfl ?_
  refine At.advance (body.site 1) (ok := true) (t := (s.set 3 (some x)).set 4 (some y)) (after := m) rfl ?_
  refine At.write (body.site 2) 5 a rfl ?_
  refine At.write (body.site 3) 6 b rfl ?_
  obtain ⟨fuel,ran⟩ := widened (p := p) (pol := pol) (m := m) callee a b
  refine At.call t (body.site 4) id ran rfl (by exact Nat.le_refl 2) rfl ?_
  cases same : a == b
  · refine At.write (body.site 7) 2 0 rfl ?_
    exact At.finish (body.site 8) (pair x y 0) rfl ⟨rfl,by change _ = pair x y (bit (a == b)); rw [same]; rfl,rfl⟩
  · refine At.write (body.site 5) 2 1 rfl ?_
    exact At.finish (body.site 6) (pair x y 1) rfl ⟨rfl,by change _ = pair x y (bit (a == b)); rw [same]; rfl,rfl⟩

def inspect [DecidableEq Instr] (p : Checked) (q : CheckedProc) (a : Atom) :
    Option (PLift (Related .equality p q (.atom a))) :=
  match a with
  | .word => (body? q wordCode 2).map fun b => ⟨words b.down⟩
  | .integer r => (body? q (integerCode r) 3).map fun b => ⟨integer b.down⟩
  | .octet => do
    let t ← target p q 4
    let child ← body? t.proc widenedCode 0
    let b ← body? q (octetCode t.name) 4
    return ⟨octet t child.down b.down⟩

end Scalar.Equal

end ViveProofs.Libraries.StructuralKeys
