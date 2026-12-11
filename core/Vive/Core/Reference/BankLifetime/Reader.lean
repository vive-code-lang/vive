-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification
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
def defaultRule : Classifier := fun q => direct q.decl q.decl.slots.length

def accepts (p : Checked) (q : CheckedProc) (op : Op) (rule : Classifier := defaultRule) : Bool :=
  match op with
  | .joinStart => true
  | .call name _ ids _ => decide (Invocation p q name ids)
  | op => rule q op

def allows (p : Checked) (q : CheckedProc) (ins : Instr) (rule : Classifier := defaultRule) :=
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

private def firstGap (p : Checked) (name : String) (rule : Classifier) : Certification.Failure := Id.run do
  for q in p.procs do
    if q.code.isEmpty && q.decl.nativeLeaf.isNone then return ⟨q.decl.name,none,"empty procedure in bank schedule"⟩
    for pc in [:q.code.size] do
      if !allows p q q.code[pc]! rule then return ⟨q.decl.name,some pc,unsupported q q.code[pc]!⟩
  return ⟨name,none,"unresolved bank positions"⟩

def certify (p : Checked) (name : String) (rule : Classifier := defaultRule) : Certification.Result (Certificate p name rule) := do
  match selected : p.findProc? name with
  | none => throw ⟨name,none,"unknown bank entry"⟩
  | some q =>
    if size : q.decl.args.length ≤ 2^63 then
      if valid : Covered p rule then return ⟨q,selected,valid,size⟩
      throw (firstGap p name rule)
    throw ⟨name,none,"argument names overlap the private bank namespace"⟩

namespace Typed

/-- Type evidence allows a storage extraction into a slot whose
    declared layout rules out a direct array owner. -/
def rule (p : Checked) : Classifier := fun q op => defaultRule q op || onlyValues p q op

abbrev Plan (p : Checked) (name : String) := Certificate p name (rule p)

end Typed

end Vive.Core.Reference.BankLifetime.Linked
