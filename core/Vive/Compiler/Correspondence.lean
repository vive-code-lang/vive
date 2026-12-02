-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources
import Vive.Compiler.Correspondence.Move
import Vive.Compiler.Inspect

/-! Optional translation validation for the actual inputs of a coverage query.
    Keep the entry's source claims separate from the whole graph's link claim. -/
namespace Vive.Compiler.Correspondence
open Core
open JsonOutput (Value object encode)

private def proved (names claims assumptions : List String) :=
  let names := names.map ("Vive.Compiler.Correspondence." ++ ·)
  object [("status",encode "proved"),("theorems",encode names),("claims",encode claims),
    ("assumptions",encode assumptions),("firstUnsupported",.null)]

private def unsupported (d : Proc) (reason : String) :=
  object [("status",encode "unsupported"),("theorems",.array []),("claims",.array []),
    ("firstUnsupported",object [("procedure",encode d.name),("sourceName",encode d.sourceName),
      ("location",encode d.location),("pc",.null),("instruction",.null),("reason",encode reason)])]

private def expressions :=
  proved ["Expression.Certificate.run","Arithmetic.stages_sound","Arithmetic.frameProduct_sound"]
    ["The entry evaluates word expressions and call arguments in source order, including byte reads and writes",
     "Checked addition, subtraction and multiplication refuse on overflow. Wrapping forms use arithmetic modulo 2^64",
     "The first refusal stops the expression with a vacant result. Either ordinary exit has the specified result and memory"]
    ["Resolved source expressions, declared inputs and a vacant final argument",
     "Ordinary Reference return, with each selected callee interpreted by its checked instructions"]

private def control :=
  proved ["Frame.Certificate.run","Link.advance_related"]
    ["The framed entry runs the authored operations, ownership transfers, branches and calls in the same order",
     "All Reference policies and fuel lengths give the same return, refusal, fault or error and the same memory"]
    ["Parsed frame and primitive operands, resolved nominal types and selected callees",
     "Fault locations may differ"]

private def ownership (q : CheckedProc) (graph : Checked) (framed : Bool) : Value :=
  match Reference.FrameOccupancy.Composition.certify (Inspect.declarations graph) graph q.decl.name with
  | .error e => unsupported q.decl e.reason
  | .ok _ =>
    let claims := ["Both ordinary exits meet the authored frame occupancy"] ++ if framed then
      ["Retained unscoped references preserve their value. Exact-root reference results project from their declared input"]
      else []
    proved [if framed then "Frame.Contract.returned" else "Expression.Certificate.returned"] claims
      ["Resolved source types and parameter modes", "Declared input occupancy, arity, byte descriptors and field counts",
       "Ordinary Reference return"]

private def sourceClaims (source : Result Authored) (input graph : Checked)
    (named : Selection.Names) (q : CheckedProc) : Value × Value := Id.run do
  let fail := unsupported q.decl
  let bad := fun e => (fail e,fail e)
  match source with
  | .error e => return bad e
  | .ok (.value c) =>
    match Expression.certify (c.concrete named) q with
    | .error e => return bad e
    | .ok _ => return (expressions,ownership q graph false)
  | .ok (.framed s) =>
    if let .error e := Frame.contract s q then return bad e
    let owned := ownership q graph true
    if let .ok c := s.expression input then
      if (Expression.certify (c.concrete named) q).isOk then return (expressions,owned)
    match Frame.certify s input graph named q with
    | .ok _ => return (control,owned)
    | .error e => return (fail e,owned)

private def selection (packageInput : Bool) (src : Selection.Inputs) (input graph : Checked) (named : Selection.Names)
    (q : CheckedProc) : Value :=
  match Selection.certify src input graph named q.decl.name with
  | .error e => unsupported q.decl e
  | .ok _ => proved ["Selection.Certificate.call",
        if packageInput then "Selection.Certificate.package" else "Selection.Certificate.definition",
        "Selection.Certificate.run"]
      ["Each reached worker matches the independently admitted instructions and positional loan contract",
       "Each typed callee agrees with the input method bindings and the linked selection, including both continuations",
       "The selected input graph and linked graph have identical Reference outcomes and memory for every fuel length"]
      ["Checked input definitions and method rows, complete reachable bodies and fixed nominal type identities",
       "Fault locations may differ"]

private def claims (packageInput : Bool) (sources : Sources) (src : Selection.Inputs)
    (input graph : Checked) (named : Selection.Names) (entry : String) : List (String × Value) := Id.run do
  let some q := graph.findProc? entry | return []
  let concrete := q.decl.params.isEmpty && !q.decl.isMethod && q.decl.nativeLeaf.isNone
  let none_ := unsupported q.decl "requires a concrete local procedure"
  let (eval,owned) := if concrete then sourceClaims (sources entry) input graph named q else (none_,none_)
  return [("sourceEvaluation",eval),("sourceOwnership",owned),
    ("selectedLink",if concrete then selection packageInput src input graph named q else none_)]

def report (files : Option Source.Files) (input : Checked) :
    Checked → Selection.Names → String → List (String × Value) :=
  let sources := files.elim (fun _ => .error "Surface syntax was not retained") (fileSources · input)
  claims false sources (Selection.standalone input) input

def reportPackage (units : List Package.Unit) (sources : List Package.Admitted) (input : Checked) :
    Checked → Selection.Names → String → List (String × Value) :=
  claims true (packageSources sources input) (Selection.packages units) input

def reportLink (before after : Checked) (rename : Link.Renaming) (entry : String) : Result Value := do
  let q ← before.procedure entry
  match Move.certify before after rename entry with
  | .error e => return unsupported q.decl e
  | .ok _ =>
    return proved ["Move.Certificate.target","Move.Certificate.run"]
      ["Rechecking the moved entry preserves selected typed targets, frame ownership, and Reference execution"]
      ["Proposed procedure renaming and unchanged nominal types", "Fault locations may differ"]

end Vive.Compiler.Correspondence
