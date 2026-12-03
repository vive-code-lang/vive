-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Atoms.Compare
import ViveProofs.Libraries.StructuralKeys.Atoms.Equal
import ViveProofs.Libraries.StructuralKeys.Atoms.Fold
import ViveProofs.Libraries.StructuralKeys.Fold
import ViveProofs.Libraries.StructuralKeys.Hash
import ViveProofs.Libraries.StructuralKeys.Owners.Compare
import ViveProofs.Libraries.StructuralKeys.Owners.Equal
import ViveProofs.Libraries.StructuralKeys.Owners.Fold

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

def Plan.arity : Plan → Nat
  | .field _ _ tail => tail.arity+1
  | _ => 0

variable [DecidableEq Instr]

mutual
  /-- Verify an ordinary paired traversal, following the actual call at
      each field and handling both ways of leaving a comparison block. -/
  def relate (p : Checked) (q : CheckedProc) (op : Relation) (plan : Plan) :
      Option (PLift (Related op p q plan)) :=
    match plan,op with
    | .atom a,.order => Scalar.Compare.inspect p q a
    | .atom a,.equality => Scalar.Equal.inspect p q a
    | .owner,.order => (body? q Owner.Compare.code 5).map fun b => ⟨Owner.Compare.related b.down⟩
    | .owner,.equality => (body? q Owner.Equal.code 5).map fun b => ⟨Owner.Equal.related b.down⟩
    | key,which => do
      let n := key.arity
      let stop := 4*n+1
      if beg : q.code[0]? = some (.step (.set 2 (.lit 1)) 1 1) ∧ VacantLocals q (2*n) ∧ q.code[stop]? = some (.ret true) then
        let pass ← follow p q which (2*n) stop beg.2.2 0 1 key
        return ⟨pass.down.related beg.2.1 beg.1⟩
      else none
  termination_by sizeOf plan * 2 + 1
  decreasing_by simp

  def follow (p : Checked) (q : CheckedProc) (op : Relation) (n stop : Nat)
      (last : q.code[stop]? = some (.ret true)) (base pc : Nat) (plan : Plan) :
      Option (PLift (Cursor op p q n pc plan)) :=
    match plan with
    | .empty => if h : pc = stop then some ⟨Cursor.empty (h ▸ last)⟩ else none
    | .field idx child tail => do
      let cmp ← target p q (pc+2)
      let .step _ cleanup rejected ← q.code[pc+2]? | none
      if h : base+1 < n ∧ Keys.Sites q cmp.name base idx pc cleanup rejected stop then
        let proof ← relate p cmp.proc op child
        let next ← follow p q op n stop last (base+2) (pc+4) tail
        return ⟨Cursor.cons cmp h.2 h.1 proof.down next.down last⟩
      else none
    | _ => none
  termination_by sizeOf plan * 2
  decreasing_by all_goals simp; omega
end

namespace Fold

variable [DecidableEq Instr]

mutual
  def inspect (p : Checked) (q : CheckedProc) (plan : Plan) : Option (PLift (Folding p q plan)) :=
    match plan with
    | .atom a => Scalar.Fold.inspect p q a
    | .owner => (body? q Owner.Fold.code 3).map fun b => ⟨Owner.Fold.folding b.down⟩
    | key => do
      let n := key.arity
      if locals : VacantLocals q n then
        let pass ← follow p q n 2 0 key
        return ⟨pass.down.folding locals⟩
      else none
  termination_by sizeOf plan * 2 + 1
  decreasing_by simp

  def follow (p : Checked) (q : CheckedProc) (n loan pc : Nat) (plan : Plan) : Option (PLift (Cursor p q n pc plan)) :=
    match plan with
    | .empty => if last : q.code[pc]? = some (.ret true) then some ⟨Cursor.empty last⟩ else none
    | .field i k tail => do
      let t ← target p q (pc+1)
      let .step _ cleanup rejected ← q.code[pc+1]? | none
      if h : 2 ≤ loan ∧ loan < n+2 ∧ Sites q t.name loan i pc cleanup rejected then
        let proof ← inspect p t.proc k
        let next ← follow p q n (loan+1) (pc+2) tail
        return ⟨Cursor.cons t h.2.2 h.1 h.2.1 proof.down next.down⟩
      else none
    | _ => none
  termination_by sizeOf plan * 2
  decreasing_by all_goals simp; omega
end

end Fold

def inspectHash [DecidableEq Instr] (p : Checked) (q : CheckedProc) (k : Plan) : Option (PLift (Hashing p q k)) := do
  let a ← target p q 0
  let f ← target p q 1
  let b ← target p q 2
  let body ← body? q (Fold.pipeline a.name f.name b.name) 0
  let initial ← body? a.proc Fold.seedCode 0
  let mix ← body? b.proc Fold.mixCode 1
  let walk ← Fold.inspect p f.proc k
  return ⟨Fold.hashing a f b initial.down walk.down mix.down body.down⟩

end ViveProofs.Libraries.StructuralKeys
