-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Fold

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

namespace Scalar.Fold
open StructuralKeys.Fold (factor bank post runs)

def wordCode : List Instr :=
  [.step (.scalar 2 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.bin .xor 1 (.reg 1) (.reg 2)) 2 2,
   .step (.bin .mul 1 (.reg 1) (.lit factor)) 3 3,
   .ret true]

def integerCode (r : IntRep) : List Instr :=
  [.step (.scalar 2 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.scalar 3 (.integer (Keys.Integer.convert r) (.reg 2) (.lit 0))) 2 2,
   .step (.bin .xor 1 (.reg 1) (.reg 3)) 3 3,
   .step (.bin .mul 1 (.reg 1) (.lit factor)) 4 4,
   .ret true]

def octetCode (name : String) : List Instr :=
  [.step (.scalar 2 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.scalar 3 (.wordOfOctet 2)) 2 2,
   .step (.call name [] [3, 1] []) 3 4,
   .ret true,
   .ret false]

def widenedCode : List Instr :=
  [.step (.bin .xor 1 (.reg 1) (.reg 0)) 1 1,
   .step (.bin .mul 1 (.reg 1) (.lit factor)) 2 2,
   .ret true]

private theorem finish (site : q.code[pc]? = some (.ret true)) (val : UInt64)
    (saved : ∀ r, Prefix (single x r) (packed n (Bank.put s 1 r))) :
    At p pol q n pc m (Bank.put s 1 val) (post x val m) :=
  At.finish site _ (saved val) ⟨rfl,rfl,rfl⟩

theorem words (body : Body q wordCode 1) : Folding p q (.atom .word) := by
  rintro pol m _ ⟨a,rfl⟩ r
  let x := Value.word a
  change ∃ fuel, Returns _ _ fuel _ _ _ (single x (update r a)) _
  apply runs
  refine Produces.start body (n := 3) (s := bank x r) ?_ rfl
  refine At.write (body.site 0) 2 a rfl ?_
  refine StructuralKeys.Fold.append (body.site 1) (body.site 2) (by decide) r a rfl rfl ?_
  exact finish (body.site 3) _ (fun _ => rfl)

theorem integer (body : Body q (integerCode rep) 2) : Folding p q (.atom (.integer rep)) := by
  intro pol m x valid r
  let a := Keys.Integer.bits rep x
  let s := bank x r
  change ∃ fuel, Returns _ _ fuel _ _ _ (single x (update r a)) _
  apply runs
  refine Produces.start body (n := 4) (s := s) ?_ rfl
  refine At.advance (body.site 0) (ok := true) (t := s.set 2 (some x)) (after := m) rfl ?_
  refine Keys.Integer.readBits (body.site 1) x valid rfl rfl ?_
  refine StructuralKeys.Fold.append (body.site 2) (body.site 3) (by decide) r a rfl rfl ?_
  exact finish (body.site 4) _ (fun _ => rfl)

private def wide (a r : UInt64) := #[word a,word r]

private theorem widened (body : Body q widenedCode 0) (a r : UInt64) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (wide a r)) m true (wide a (update r a)) m := by
  let tag := update r a
  let s := (Bank.empty.put 0 a).put 1 r
  have last (v : UInt64) : At p pol q 2 2 m (s.put 1 v) (fun ok fields t => ok = true ∧ fields = wide a v ∧ t = m) :=
    At.finish (body.site 2) (wide a v) rfl ⟨rfl,rfl,rfl⟩
  have out : Produces p pol (Machine.frame q (wide a r)) m
      (fun ok fields t => ok = true ∧ fields = wide a tag ∧ t = m) := by
    refine Produces.start body (n := 2) (s := s) ?_ rfl
    exact StructuralKeys.Fold.append (body.site 0) (body.site 1) (by decide) r a rfl rfl (last tag)
  obtain ⟨fuel,_,_,_,ran,rfl,rfl,rfl⟩ := out
  exact ⟨fuel,ran⟩

private theorem call (t : Target p) (body : Body q (octetCode t.name) 2) (i : UInt8) (r after : UInt64)
    (ran : Returns p pol fuel (Machine.frame t.proc (wide i.toUInt64 r)) m true (wide i.toUInt64 after) m) :
    Produces p pol (Machine.frame q (single (.octet i) r)) m (post (.octet i) after m) := by
  let x := Value.octet i
  let s := bank x r
  refine Produces.start body (n := 4) (s := s) ?_ rfl
  refine At.advance (body.site 0) (ok := true) (t := s.set 2 (some x)) (after := m) rfl ?_
  refine At.write (body.site 1) 3 i.toUInt64 rfl ?_
  refine At.call t (body.site 2) (·.put 1 after) ran rfl (by exact Nat.le_refl 2) rfl ?_
  exact finish (body.site 3) after (fun _ => rfl)

theorem octet (t : Target p) (callee : Body t.proc widenedCode 0) (body : Body q (octetCode t.name) 2) :
    Folding p q (.atom .octet) := by
  rintro pol m _ ⟨i,rfl⟩ r
  obtain ⟨fuel,ran⟩ := widened (p := p) (pol := pol) (m := m) callee i.toUInt64 r
  exact runs (call t body i r _ ran)

def inspect [DecidableEq Instr] (p : Checked) (q : CheckedProc) (a : Atom) :
    Option (PLift (Folding p q (.atom a))) :=
  match a with
  | .word => (body? q wordCode 1).map fun b => ⟨words b.down⟩
  | .integer r => (body? q (integerCode r) 2).map fun b => ⟨integer b.down⟩
  | .octet => do
    let t ← target p q 2
    let child ← body? t.proc widenedCode 0
    let b ← body? q (octetCode t.name) 2
    return ⟨octet t child.down b.down⟩

end Scalar.Fold

end ViveProofs.Libraries.StructuralKeys
