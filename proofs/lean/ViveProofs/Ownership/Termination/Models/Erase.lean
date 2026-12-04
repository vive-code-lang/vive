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

def entries := [entry .remove,entry .clear,entry .truncate]

end Erasing

end ViveProofs.Ownership.Termination.Models
