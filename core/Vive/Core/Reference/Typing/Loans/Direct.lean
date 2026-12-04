-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Frame

/-! A direct body constructs its references or slices by borrowing,
    taking a slice, or receiving one from a callee. Extraction from
    stored fields needs the physical ancestry of the stored payload. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing

def readType (t : Ty) := t matches .ref _ | .slice _

/-- The operations whose proof consumes stored field ancestry. -/
def payloads (g : Env) (op : Op) : List Nat := match op with
  | .pack _ ids => if partitioned g op then ids else []
  | .unpack _ ids | .caseOf _ _ ids false => ids
  | _ => []

def Direct (g : Env) (op : Op) := ∀ i ∈ payloads g op, readType (g.ty i) = false

instance : Decidable (Direct g op) := by unfold Direct; infer_instance

def NamedResult (d : Proc) := ∃ dst ∈ d.args, readType dst.ty ∧ dst.origins.isSome

instance : Decidable (NamedResult d) := by unfold NamedResult; infer_instance

def DirectInstruction (g : Env) : Instr → Prop
  | .step op .. => Direct g op
  | _ => True

instance : Decidable (DirectInstruction g ins) := by unfold DirectInstruction; split <;> infer_instance

def DirectBody (p : Checked) (q : CheckedProc) : Prop :=
  ∀ ins ∈ q.code.toList, DirectInstruction (env p q.decl {}) ins

instance : Decidable (DirectBody p q) := by unfold DirectBody; infer_instance

/-- A sufficient syntactic criterion for all reached sites. Only
    workers which declare a named result need the path invariant. -/
def DirectCode (p : Checked) := ∀ q ∈ p.procs, NamedResult q.decl → DirectBody p q

instance : Decidable (DirectCode p) := by unfold DirectCode; infer_instance

end Vive.Core.Reference.Typed.Loans
