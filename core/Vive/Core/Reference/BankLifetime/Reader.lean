-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification
import Vive.Certification.Traversal
import Vive.Core.IR.Display
import Vive.Core.Reference.Interleaving.Instructions
import Vive.Core.Reference.BankLifetime.Rules

/-! The linked bank reader checks control flow, call positions and
    origins. Its evidence is consumed by the scheduler proofs. -/
namespace Vive.Core.Reference.BankLifetime.Linked
open Interleaving.Schedule (bounds)

def Invocation (p : Checked) (caller : CheckedProc) (name : String) (ids : List Nat) :=
  Passable caller.decl.slots.length ids ∧
    (p.findProc? name).map (fun q => q.decl.args.length) = some ids.length

instance (p caller name ids) : Decidable (Invocation p caller name ids) := by unfold Invocation; infer_instance

abbrev Classifier := CheckedProc → Op → Bool
@[inline] def defaultRule : Classifier := fun q op => direct q.decl q.decl.slots.length op

@[inline] def accepts (p : Checked) (q : CheckedProc) (op : Op) (rule : Classifier := defaultRule) : Bool :=
  match op with
  | .joinStart => true
  | .call name _ ids _ => decide (Invocation p q name ids)
  | op => rule q op

@[inline] def allows (p : Checked) (q : CheckedProc) (ins : Instr) (rule : Classifier := defaultRule) :=
  bounds q.code.size ins && match ins with
    | .step op .. => accepts p q op rule
    | _ => true

def Body (p : Checked) (q : CheckedProc) (rule : Classifier := defaultRule) : Prop :=
  (q.code.size > 0 ∨ q.decl.nativeLeaf.isSome) ∧ ∀ pc : Fin q.code.size, allows p q q.code[pc.val] rule = true

instance (p q rule) : Decidable (Body p q rule) := by unfold Body; infer_instance

/-- The finite program only transfers direct word-array owners through
    calls, joins, moves and the accepted bank operations. -/
def Covered (p : Checked) (rule : Classifier := defaultRule) := ∀ q ∈ p.procs, Body p q rule
instance (p rule) : Decidable (Covered p rule) := by unfold Covered; infer_instance

structure Certificate (p : Checked) (name : String) (rule : Classifier := defaultRule) where
  root : CheckedProc
  found : p.findProc? name = some root
  plan : Covered p rule
  size : root.decl.args.length ≤ 2^63

private def unsupported (q : CheckedProc) (ins : Instr) : String :=
  if !Interleaving.Schedule.bounds q.code.size ins then "bank control transfer outside the procedure"
  else match ins with
    | .step (.call name _ args _) .. =>
      if !decide args.Nodup then s!"repeated bank position in call to {name}"
      else s!"unresolved bank positions or arity in call to {name}"
    | .step (.bank .cleanup) .. => "bank cleanup needs the declared retention of each surviving owner"
    | .step op .. => s!"unresolved direct owner origin through {op.describe}"
    | _ => "unresolved bank transfer"

@[inline] private def checkBody (p : Checked) (rule : Classifier) (q : CheckedProc) :
    Certification.Result (PLift (Body p q rule)) := do
  if entry : q.code.size > 0 ∨ q.decl.nativeLeaf.isSome then
    match gap : q.code.findFinIdx? (fun ins => !allows p q ins rule) with
    | some pc => throw ⟨q.decl.name, some pc.val, unsupported q q.code[pc.val]⟩
    | none =>
      return ⟨entry, fun pc => by
        have valid := Array.findFinIdx?_eq_none_iff.mp gap _ (Array.getElem_mem pc.isLt)
        simpa using valid⟩
  throw ⟨q.decl.name, none, "empty procedure in bank schedule"⟩

def certify (p : Checked) (name : String) (rule : Classifier := defaultRule) : Certification.Result (Certificate p name rule) := do
  match selected : p.findProc? name with
  | none => throw ⟨name, none, "unknown bank entry"⟩
  | some q =>
    if size : q.decl.args.length ≤ 2^63 then
      let valid ← inline (Certification.all (checkBody p rule) p.procs)
      return ⟨q, selected, valid.down, size⟩
    throw ⟨name, none, "argument names overlap the private bank namespace"⟩

namespace Typed

/-- Type evidence allows a storage extraction into a slot whose
    declared layout rules out a direct array owner. -/
def rule (p : Checked) : Classifier := fun q op => defaultRule q op || onlyValues p q op

abbrev Plan (p : Checked) (name : String) := Certificate p name (rule p)

end Typed

end Vive.Core.Reference.BankLifetime.Linked
