-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Resolver.Projection

/-! The protected-field policy applies to prepared procedures
    with projected actuals. The two explicit place readers
    may initialize their generated destinations. -/
namespace ViveProofs.CoreSyntax.StorageOp.Resolver.Projection
open Vive.Core
open Admission (Resolution)

def Enabled (r : Resolution) (line : Line) :=
  r.projected ∧ line.words.headD "" ∉ ["read.place","borrow.place"]

instance : Decidable (Enabled r line) := by unfold Enabled; infer_instance

def Allowed (r : Resolution) (line : Line) : Instr → Prop
  | .step op .. => Enabled r line → ∀ u ∈ (Typing.operands op).1, ¬Protected r.operands u
  | _ => True

def Blame (r : Resolution) (line : Line) (n : String) : Instr → Prop
  | .step op .. => Enabled r line ∧ Last r.operands (Typing.operands op).1 n
  | _ => False

private theorem read (r : Resolution) (line : Line) (op : Op) :
    r.readOnly? line (.step op yes no) = if Enabled r line then last r.operands (Typing.operands op).1 else none := by
  have marked_ : (r.projected && !["read.place","borrow.place"].contains (line.words.headD "")) ↔ Enabled r line := by
    simp [Enabled]
  by_cases on : Enabled r line
  · simp only [Resolution.readOnly?,marked_.mpr on,guard,on,↓reduceIte,pure_bind]
    exact fold _ op
  · simp only [Resolution.readOnly?,marked_,guard,on,↓reduceIte]
    rfl

theorem allowed_iff (r : Resolution) : r.readOnly? line ins = none ↔ Allowed r line ins := by
  cases ins <;> try {simp [Resolution.readOnly?,Allowed]}
  rw [read]
  by_cases e : Enabled r line <;> simp [Allowed,e,absent]

theorem blame_iff (r : Resolution) : r.readOnly? line ins = some n ↔ Blame r line n ins := by
  cases ins <;> try {simp [Resolution.readOnly?,Blame]}
  rw [read]
  by_cases e : Enabled r line <;> simp [Blame,e,last_iff]

end ViveProofs.CoreSyntax.StorageOp.Resolver.Projection
