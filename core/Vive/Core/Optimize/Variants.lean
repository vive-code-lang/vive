-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow.Solver
import Vive.Core.Check.SlotNames
import Vive.Core.CallFrame.Model

namespace Vive.Core.Optimizer.Variants

/-- Possible tags of one demanded slot, as a mask over its declared cases. -/
def count? (records : List Record) (ty : Ty) : Option Nat := do
  let .named name _ := ty | none
  let r ← records.find? (·.name == name)
  if r.cases.isEmpty then none else some r.cases.length

def alternatives? (records : List Record) (p : CheckedProc) (i : Nat) :=
  count? records (Check.slotAt p.decl i).ty.referent

def arm (tag : Nat) := BitMask.bit tag
def allTags (n : Nat) := BitMask.full n
def remove (tags : BitMask) (tag : Nat) := tags.without (arm tag)

inductive Action where
  | write (tag : Nat)
  | test (tag : Nat)
  | other

@[inline] def action (i : Nat) : Op → Action
  | .inject dst tag _ => if dst == i then .write tag.toUInt64.toNat else .other
  | .caseOf src tag .. => if src == i then .test tag else .other
  | _ => .other

/-- A successful or refused test restricts the possible incoming tags.
    An operand consumed or replaced by the operation loses that fact. -/
def refine (i all tags : Nat) (op : Op) (ok : Bool) : Option Nat :=
  let after := fun current => if current != all && CallFrame.keeps {} i ok op then current else all
  match action i op with
  | .write tag => some (arm tag)
  | .test tag =>
    let accepted := if ok then tags &&& arm tag else remove tags tag
    if accepted == 0 then none else some (after accepted)
  | .other => some (after tags)

def edges (q : CheckedProc) (i all pc tags : Nat) : List (Nat × Nat) :=
  match q.code[pc]? with
  | some (.jump dst) => [(dst,tags)]
  | some (.step op yes no) =>
    let edge := fun ok dst rest => match refine i all tags op ok with
      | some out => (dst,out) :: rest
      | none => rest
    edge true yes (if CallFrame.canRefuse op then edge false no [] else [])
  | _ => []

def solve (q : CheckedProc) (i n : Nat) :=
  Analysis.forward q.code.size (allTags n) (· ||| ·) (edges q i (allTags n))

def predict (possible tag : Nat) : Option Bool :=
  if possible == arm tag then some true else
  if possible &&& arm tag == 0 then some false else none

def choice (p : CheckedProc) (i : Nat) (table : Array (Option Nat)) (pc : Nat) : Option Bool := do
  let some (.step (.caseOf src tag _ _) ..) := p.code[pc]? | none
  guard (src == i)
  predict (← table[pc]?.join) tag

def install (records : List Record) (p : CheckedProc) (out : Array (Option Bool)) (i : Nat) : Array (Option Bool) :=
  match (alternatives? records p i).bind (solve p i) with
  | none => out
  | some table => out.mapIdx fun pc previous => choice p i table pc <|> previous

def workerDecisions (records : List Record) (p : CheckedProc) : Array (Option Bool) :=
  let slots := p.code.foldl (init := []) fun xs ins => match ins with
    | .step (.caseOf i ..) .. => xs.insert i
    | _ => xs
  if slots.isEmpty then #[] else
  slots.foldl (install records p) (Array.replicate p.code.size none)

/-- Choose the variant solver once for all workers in a graph. -/
@[macro_inline] def decisions (records : List Record) : CheckedProc → Array (Option Bool) :=
  if records.any (fun r => !r.cases.isEmpty) then workerDecisions records else fun _ => #[]

end Vive.Core.Optimizer.Variants
