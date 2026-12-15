-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Core.FormalPlan.Rows
import Vive.Core.ScalarInputs.Forwarding

namespace Vive.Core.ScalarInputs

open FormalPlan (Uses Rows clearWritten)

/-- Start with eligible inputs. The native plan also restricts their types. -/
@[inline] def inputRows (q : CheckedProc) (candidate : Slot → Bool) : Rows :=
  let args := q.decl.args.toArray
  withAllowedSlots args q fun allowed =>
    args.mapIdx fun i arg => if candidate arg && allowed i then some [] else none

def initial (proc : CheckedProc) : Rows :=
  -- Passing a scalar read by value beside a loan avoids a second
  -- pointer to the same storage.
  let loan := proc.decl.nativeLeaf.isNone && proc.decl.args.any (fun s => s.sharedReferenceInput && s.ty.referent.isScalar)
  inputRows proc fun s => s.ty == .word || loan && s.ty.isScalar

/-- Borrowing a scalar preserves its value, but the worker needs its
    address. Forward the caller's storage without making a local copy. -/
def addressed? : Instr → Option Nat
  | .step (.borrow _ src ⟨false,[]⟩) .. => some src
  | _ => none

/-- Native scalar plans use worker names. A generic declaration also needs
    the type tuple that selects the worker at each forwarded position. -/
@[inline] def retain (d : Proc) (target : String → List Ty → α) (slots : Uses α) : Instr → Uses α
  | .step (.call name ts args windows) .. =>
    Analysis.withMembers windows.length (windows.map (·.position)) fun projected =>
      FormalPlan.forward (target name ts) projected slots args
  | .step (.bank cmd) .. =>
    slots.mapIdx fun i row => if bankKeeps d cmd i then row else none
  | .step op .. =>
    match clobbers true op with
    | some changed => clearWritten slots changed
    | none => #[] -- No formal can regain eligibility.
  | _ => slots

/-- For each input, a local write or the typed positions that must preserve it. -/
def bodyUses (q : CheckedProc) : Uses ProcInstance :=
  let args := q.decl.args.toArray
  if q.decl.nativeLeaf.isSome then
    Foreign.withRetainedInputs q.decl args fun allowed =>
      args.mapIdx fun i _ => if allowed i then some [] else none
  else q.code.foldl (retain q.decl ProcInstance.mk) (Array.replicate args.size (some []))

def retainWords (d : Proc) := retain d fun name _ => name

def wordStep (d : Proc) (slots : Rows) (ins : Instr) : Rows :=
  let kept := retainWords d slots ins
  (addressed? ins).elim kept fun i => kept.setIfInBounds i none

/-- Scan the body once. Writes discard a formal, and calls record the positions
    that must retain it for the caller to use its input value. -/
def wordRules (proc : CheckedProc) : FormalPlan.Rules :=
  let slots := initial proc
  if slots.all Option.isNone then [] else
    Analysis.Indexed.entries (proc.code.foldl (wordStep proc.decl) slots) id

def planFormals (plan : FormalPlan.Plan) : List Formal :=
  plan.flatMap fun (name,positions) => positions.map (name,·)

/-- For distinct worker names, the solver's fixed point already answers
    every per-formal check. Resolve ambiguous names by the ordinary rule. -/
def buildPlan (p : Checked) : FormalPlan.Plan :=
  let plan := FormalPlan.solve (p.procs.map fun proc => (proc.decl.name,wordRules proc))
  if plan.isEmpty || allDistinct (p.procs.map (·.decl.name)) then plan else
  let xs := planFormals plan
  if xs.all (validates p xs) then plan else []

end Vive.Core.ScalarInputs
