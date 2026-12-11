-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Reader.Relations
import ViveProofs.Libraries.StructuralKeys.Atoms.Fold
import ViveProofs.Libraries.StructuralKeys.Fold
import ViveProofs.Libraries.StructuralKeys.Hash
import ViveProofs.Libraries.StructuralKeys.Owners.Fold

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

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
