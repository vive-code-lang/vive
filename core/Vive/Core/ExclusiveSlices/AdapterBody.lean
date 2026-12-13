-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

/-! A slice adapter has one call between two sequences of ordinary
    instructions. A label belongs to its instruction, so edits before
    the call or on either exit cannot leave a stale branch target. -/
namespace Vive.Core.ExclusiveSlices

def liveSlot (name : String) (ty : Ty) : Slot := {name,ty,live := true}

/-- Preserve structured operands even for formals named `with` or `else`. -/
def wrapperCall (d : Proc) (target : String) (args : List String) (edge : Check.Continuation) : Line :=
  {location := d.location, content := .invoke ⟨target,⟨some args,[]⟩,edge⟩,
   issuers := if d.isPrivate then #[some d.origin] else #[], resolvedCall := some (d.params.map Ty.var)}

namespace AdapterBody

structure Step where
  code : String
  arg : String
  rest : List String
  label? : Option String := none

def op (code arg : String) (rest : List String := []) : Step := {code, arg, rest}

/-- An adapter that refuses before entry still owns the handler's taken inputs. -/
def drops (refused : Std.HashSet String) (inputs : List Slot) : List Step :=
  inputs.reverse.filterMap fun s =>
    if s.live && !refused.contains s.name then some (op "drop" s.name) else none

def Step.named (s : Step) (label : String) := {s with label? := some label}

def Step.otherwise (s : Step) (label : String) := {s with rest := s.rest ++ ["else",label]}

def Step.retry (s : Step) (label : String) := (s.otherwise label).named label

def Step.line (site : String) (s : Step) : Line :=
  {location := site, content := .text (s.code :: s.arg :: s.rest)}

end AdapterBody

structure AdapterBody where
  before : List AdapterBody.Step
  target : String
  args : List String
  edge : Check.Continuation
  callLabel? : Option String := none
  after : List AdapterBody.Step

def AdapterBody.lines (a : AdapterBody) (d : Proc) : Array Line :=
  let call := wrapperCall d a.target a.args a.edge
  (a.before.map (Step.line d.location) ++ call :: a.after.map (Step.line d.location)).toArray

def AdapterBody.labels (a : AdapterBody) : List (String × Nat) :=
  let labels := a.before.map Step.label? ++ a.callLabel? :: a.after.map Step.label?
  labels.zipIdx.filterMap fun (name,pc) => name.map (·,pc)

/-- An adapter shares its handler's source identity and type parameters.
    Its own signature has physical formals with the two explicit exit masks. -/
structure Wrapper where
  name : String
  args : List Slot
  locals : List Slot
  yes : List String
  no : List String
  requiredReadOnly : List Nat
  windows : List ChildWindow
  code : AdapterBody

def Wrapper.install (w : Wrapper) (d : Proc) : Proc :=
  {d with
   name := w.name, args := w.args, locals := w.locals, yes := w.yes, no := w.no,
   requiredReadOnly := w.requiredReadOnly, childWindows := w.windows,
   isPrivate := true, isMethod := false, valueInputs := [], stagedResults := [],
   tabulate := none, byteMap := none, body := w.code.lines d, labels := w.code.labels}

end Vive.Core.ExclusiveSlices
