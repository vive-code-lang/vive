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

def octetCode : List Instr :=
  [.step (.scalar 2 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.scalar 3 (.wordOfOctet 2)) 2 2,
   .step (.bin .xor 1 (.reg 1) (.reg 3)) 3 3,
   .step (.bin .mul 1 (.reg 1) (.lit factor)) 4 4,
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

theorem octet (body : Body q octetCode 2) : Folding p q (.atom .octet) := by
  rintro pol m _ ⟨i,rfl⟩ r
  let x := Value.octet i
  let s := bank x r
  change ∃ fuel, Returns _ _ fuel _ _ _ (single x (update r i.toUInt64)) _
  apply runs
  refine Produces.start body (n := 4) (s := s) ?_ rfl
  refine At.advance (body.site 0) (ok := true) (t := s.set 2 (some x)) (after := m) rfl ?_
  refine At.write (body.site 1) 3 i.toUInt64 rfl ?_
  refine StructuralKeys.Fold.append (body.site 2) (body.site 3) (by decide) r i.toUInt64 rfl rfl ?_
  exact finish (body.site 4) _ (fun _ => rfl)

def inspect [DecidableEq Instr] (p : Checked) (q : CheckedProc) (a : Atom) :
    Option (PLift (Folding p q (.atom a))) :=
  match a with
  | .word => (body? q wordCode 1).map fun b => ⟨words b.down⟩
  | .integer r => (body? q (integerCode r) 2).map fun b => ⟨integer b.down⟩
  | .octet => (body? q octetCode 2).map fun b => ⟨octet b.down⟩

end Scalar.Fold

end ViveProofs.Libraries.StructuralKeys
