-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Mutable
import ViveProofs.Ownership.Termination.Models.Vector

/-!
# Retained validity after vector erasure

Removing a word, truncating to a prefix and clearing
preserve the receiver representation. The supplied model
checks the complete move and compaction loops.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Library.WordVector
open Library.Adapter (Layout)
open ViveProofs.Libraries.Authored.Catalog (scalar)

namespace Erasing

def receiver : Receiver Request := ⟨.vec,fun v a b p m => ⟨v.val,v.property,a,b,p,m⟩⟩

def entry (op : Erase.Operation) : Entry :=
  let result := decide (op = .remove)
  let l := scalar (if op = .clear then 1 else 2) result
  mutation receiver op.arity result (spec := l.spec op.spec) (fun g q => (Erase.cases_ g op).project? l q)
    (by intro _ _ _ _ _; cases op <;> exact ⟨rfl,rfl,rfl⟩)
    (retaining (by cases op <;> exact ⟨rfl,rfl⟩) (fun r => ⟨op.updated r,(op.retained r).1⟩) (by intro r; cases op <;> rfl))

def moved (r : Request) (op : Edit.Operation) := if op.ok r then op.update r else r.vec

private theorem valid (r : Request) (op : Edit.Operation) : (moved r op).Valid := by
  unfold moved
  split
  · exact (op.updated r).1
  · exact r.valid

def edit (op : Edit.Operation) (keep : op ≠ .release) : Entry :=
  let result := decide (op ≠ .swap)
  let width := match op with | .swapRemove => 2 | .pop | .release => 1 | _ => 3
  let l := scalar width result
  mutation receiver op.arity result (spec := l.spec op.spec) (fun g q => (Edit.cases_ g op).project? l q)
    (by intro _ _ _ _ _; cases op <;> exact ⟨rfl,rfl,rfl⟩)
    (retaining (by cases op <;> exact ⟨rfl,rfl⟩) (fun r => ⟨moved r op,valid r op⟩) (by
      intro r
      unfold Edit.Operation.spec Edit.Operation.owner moved
      rw [if_neg keep]
      cases op <;> rfl))

def entries := [entry .remove,entry .clear,entry .truncate,edit .swapRemove (by decide),
  edit .replace (by decide),edit .swap (by decide)]

end Erasing

end ViveProofs.Ownership.Termination.Models
