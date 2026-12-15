-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Analysis.Indexed.Entries
import Vive.Core.FormalPlan
import Vive.Core.ScalarInputs.Forwarding

namespace Vive.Core.ScalarInputs

abbrev Retained (α : Type) := Array (Option (List (α × Nat)))
abbrev WordSlots := Retained String

def initial (proc : CheckedProc) : WordSlots :=
  let args := proc.decl.args.toArray
  -- A scalar read beside a loan can use the same home. Passing the
  -- read by value avoids a second pointer to that storage.
  let loan := proc.decl.nativeLeaf.isNone && proc.decl.args.any (fun s => s.sharedReferenceInput && s.ty.referent.isScalar)
  withAllowedSlots args proc fun allowed =>
    args.mapIdx fun i arg =>
      if (arg.ty == .word || loan && arg.ty.isScalar) && allowed i then some [] else none

@[inline] def pass (name : α) (window : Nat → Bool) (slots : Retained α) (pos : Nat × Nat) :=
  let (a,j) := pos
  match slots[a]? with
  | some (some needs) => slots.set! a (if window j then none else some ((name,j) :: needs))
  | _ => slots

/-- Borrowing a scalar preserves its value, but the worker needs its
    address. Forward the caller's storage without making a local copy. -/
def addressed? : Instr → Option Nat
  | .step (.borrow _ src ⟨false,[]⟩) .. => some src
  | _ => none

/-- Keep a single fold across instruction footprints when specializing the call rule. -/
@[noinline] def clearWritten (slots : Retained α) (changed : List Nat) :=
  changed.foldl (fun rows i => rows.setIfInBounds i none) slots

/-- Native scalar plans use worker names. A generic declaration also needs
    the type tuple that selects the worker at each forwarded position. -/
@[inline] def retain (d : Proc) (target : String → List Ty → α) (slots : Retained α) : Instr → Retained α
  | .step (.call name ts args windows) .. =>
    let callee := target name ts
    Analysis.Indexed.foldl args slots fun rows j a => pass callee (fun k => windows.any (·.position == k)) rows (a,j)
  | .step (.bank cmd) .. =>
    slots.mapIdx fun i row => if bankKeeps d cmd i then row else none
  | .step op .. =>
    match clobbers true op with
    | some changed => clearWritten slots changed
    | none => #[] -- No formal can regain eligibility.
  | _ => slots

/-- For each input, a local write or the typed positions that must preserve it. -/
def bodyUses (q : CheckedProc) : Retained ProcInstance :=
  let args := q.decl.args.toArray
  if q.decl.nativeLeaf.isSome then
    Foreign.withRetainedInputs q.decl args fun allowed =>
      args.mapIdx fun i _ => if allowed i then some [] else none
  else q.code.foldl (retain q.decl ProcInstance.mk) (Array.replicate args.size (some []))

def retainWords (d : Proc) := retain d fun name _ => name

def wordStep (d : Proc) (slots : WordSlots) (ins : Instr) : WordSlots :=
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

/-- Check all protected formals against this instruction's footprint. -/
def primitiveGroup (d : Proc) (members : Std.HashSet Nat) : Op → Bool
  | .bank cmd => members.toList.all (bankKeeps d cmd)
  | op =>
    match clobbers true op with
    | some changed => changed.all fun i => !members.contains i
    | none => members.isEmpty

def permitsGroup (d : Proc) (formals : Std.HashSet Formal) (members : Std.HashSet Nat) : Instr → Bool
  | .step (.call name _ args windows) .. => Analysis.Indexed.all args fun j a =>
    !members.contains a || (formals.contains (name,j) && !windows.any (·.position == j))
  | .step op .. => primitiveGroup d members op
  | _ => true

/-- Resolve the procedure once and check its kept positions together. -/
def validatesGroup (workers : Std.HashMap String CheckedProc) (formals : Std.HashSet Formal)
    (group : String × List Nat) : Bool :=
  group.2.isEmpty || (workers[group.1]?).any fun proc =>
    let members := Std.HashSet.ofList group.2
    withAllowedSlots proc.decl.args.toArray proc fun allowed =>
      group.2.all allowed && proc.code.all (permitsGroup proc.decl formals members)

/-- Share the procedure and position indexes across the entire certificate. -/
def validatesPlan (p : Checked) (plan : FormalPlan.Plan) :=
  plan.isEmpty || plan.all (validatesGroup p.proceduresByName (.ofList (planFormals plan)))

/-- Check the closed set with the same per-instruction rule used for named inputs. -/
def buildPlan (p : Checked) : FormalPlan.Plan :=
  let plan := FormalPlan.solve (p.procs.map fun proc => (proc.decl.name,wordRules proc))
  if validatesPlan p plan then plan else []

end Vive.Core.ScalarInputs
