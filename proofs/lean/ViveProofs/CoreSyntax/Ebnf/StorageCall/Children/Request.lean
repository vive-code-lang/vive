-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ExclusiveSlices.Lines
import ViveProofs.CoreSyntax.Types.NameArgs

/-! A child request retains the target, owning place, ordered
    coordinates, remaining inputs and source continuation.
    The separate edit route selects a resident worker. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Line ProcedureScope Record nameArg)
open Vive.Core.ExclusiveSlices (Child Names ChildTargets EditTargets children editOwner lowerLine)
namespace Children

inductive Access where
  | split (cut : String)
  | window (offset count : String)
  | ranges (a b c d : String)
  | edit (index : String)

def Access.op : Access → String
  | .split _ => "split.call"
  | .window .. => "window.call"
  | .ranges .. => "ranges.call"
  | .edit _ => "edit.call"

def Access.bounds : Access → List String
  | .split k | .edit k => [k]
  | .window a b => [a,b]
  | .ranges a b c d => [a,b,c,d]

def Access.suffix : Access → String
  | .split _ => "_split"
  | .window .. => "_window"
  | .ranges .. => "_ranges"
  | .edit _ => ""

structure Request where
  target : String
  parent : String
  access : Access
  rest : List String

def Request.words (r : Request) := [r.access.op,r.target,r.parent] ++ r.access.bounds ++ r.rest

def renamed (target worker : String) :=
  worker ++ target.dropWhile (· != '<')

def Request.place (r : Request) (n : Names) : Option Child → List String
  | some c => [n.root,c.first,c.count]
  | none => [r.parent]

def Request.line (r : Request) (n : Names) (site : Line) (worker : String) (c : Option Child) : Line :=
  {site with issuers := #[], content := ["call",renamed r.target worker] ++ r.place n c ++ r.access.bounds ++ r.rest}

def Request.receiver (r : Request) (spans : List Child) := spans.find? (·.name == r.parent)

def Request.worker (r : Request) (internal : String) (child : Option Child) :=
  let base := internal ++ r.access.suffix
  if child.isSome then base ++ "_child" else base

def Chosen (scope : ProcedureScope) (d : Proc) (line : Line) (target : String) (callee : Proc) :=
  ∃ name args, Types.NameArgs target name args ∧ scope.resolveAt d.layoutSite line.issuedIn name = .ok callee

def Request.borrow (r : Request) (ids : ChildTargets) (callee : Proc) (spans : List Child) : Option (String × Option Child) := do
  let internal ← ids[callee.name]?
  guard ((children callee).length == (if r.access matches .window .. then 1 else 2))
  let c := r.receiver spans
  return (r.worker internal c,c)

def Request.edit (r : Request) (records : List Record) (d callee : Proc) (edits : EditTargets) (spans : List Child) :
    Option (String × Option Child) := do
  let kind := editOwner records d r.parent
  let worker ← edits[(callee.name,kind)]?
  if kind != .child then return (worker,none)
  return (worker,some (←r.receiver spans))

def Request.choose (r : Request) (records : List Record) (d callee : Proc) (ids : ChildTargets) (edits : EditTargets)
    (spans : List Child) :=
  match r.access with
  | .edit _ => r.edit records d callee edits spans
  | _ => r.borrow ids callee spans

def Result (records : List Record) (scope : ProcedureScope) (ids : ChildTargets) (edits : EditTargets)
    (n : Names) (d : Proc) (spans : List Child) (line : Line) (r : Request) (out : Line) :=
  ∃ callee worker c, Chosen scope d line r.target callee ∧ r.choose records d callee ids edits spans = some (worker,c) ∧
    out = r.line n line worker c

end Children

end ViveProofs.CoreSyntax.Ebnf.StorageCall
