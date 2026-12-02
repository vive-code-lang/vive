-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources
import Vive.Compiler.Correspondence.Move
import Vive.Compiler.Correspondence.Progress
import Vive.Compiler.Correspondence.Unpack
import Vive.Compiler.ProofReport

/-! Optional translation validation for the actual inputs of a coverage query.
    Keep the entry's source claims separate from the whole graph's link claim. -/
namespace Vive.Compiler.Correspondence
open Core
open JsonOutput (Value object encode)

private def proved (names claims assumptions : List String) :=
  ProofReport.proved (names.map ("Vive.Compiler.Correspondence." ++ ·)) claims assumptions

private def unsupported (d : Proc) (reason : String) :=
  ProofReport.unsupportedAt d.name (some d) none reason

private def expressions (cert : Expression.Certificate c q) : Value :=
  let pure := cert.body.actions.all Action.pure && q.decl.args.all (·.ty == .word)
  let arithmetic := ["Expression.Certificate.run","Arithmetic.stages_sound","Arithmetic.frameProduct_sound",
    "Arithmetic.divide_sound","Arithmetic.shifts","Arithmetic.shift_guard"]
  let claims := ["The entry evaluates word expressions and call arguments in source order, including byte reads and writes",
    "Checked addition, subtraction and multiplication refuse on overflow. Wrapping forms use arithmetic modulo 2^64",
    "Ordinary shifts check their counts and left-shift overflow. Wrapping counts are reduced modulo 64",
    "Division by zero refuses. The first refusal stops evaluation. Success returns the specified word and both ordinary exits preserve the specified memory"]
  if pure then
    proved (arithmetic ++ ["Expression.Certificate.progress"])
      (claims ++ ["For every input the entry terminates with sufficient fuel and leaves memory unchanged"])
      ["Resolved word expressions, live word inputs and a vacant final argument"]
  else
    proved arithmetic claims ["Resolved source expressions, declared inputs and a vacant final argument",
      "Ordinary Reference return, with each selected callee interpreted by its checked instructions"]

private def control :=
  proved ["Frame.Certificate.run","Link.advance_related"]
    ["The framed entry runs the authored operations, ownership transfers, branches and calls in the same order",
     "All Reference policies and fuel lengths give the same return, refusal, fault or error and the same memory"]
    ["Parsed frame and primitive operands, resolved nominal types and selected callees",
     "Fault locations may differ"]

private def ownership (graph : Checked) (root : String) (checks : ProofReport.EntryChecks graph root)
    (framed : Bool) : Value :=
  match checks.frame with
  | .error e => ProofReport.unsupported graph e.procedure e.pc e.reason
  | .ok _ =>
    let claims := ["Both ordinary exits meet the authored frame occupancy"] ++ if framed then
      ["Retained unscoped references preserve their value. Exact-root reference results project from their declared input"]
      else []
    proved [if framed then "Frame.Contract.returned" else "Expression.Certificate.returned"] claims
      ["Resolved source types and parameter modes", "Declared input occupancy, arity, byte descriptors and field counts",
       "Ordinary Reference return"]

private def sourceClaims (source : Result Authored) (input graph : Checked)
    (named : Selection.Names) (q : CheckedProc) (checks : ProofReport.EntryChecks graph q.decl.name) :
    List (String × Value) := Id.run do
  let pair := fun e o => [("sourceEvaluation",e),("sourceOwnership",o)]
  let fail := unsupported q.decl
  let bad := fun e => pair (fail e) (fail e)
  match source with
  | .error e => return bad e
  | .ok (.value c) =>
    match Expression.certify (c.concrete named) q with
    | .error e => return bad e
    | .ok cert => return pair (expressions cert) (ownership graph q.decl.name checks false)
  | .ok (.framed s) =>
    if let .error e := Frame.contract s q then return ("sourceContract",fail e) :: bad e
    let sig := match checks.types with
      | .error e => ProofReport.unsupported graph e.procedure e.pc e.reason
      | .ok _ => proved ["Frame.Contract.checkedExit"]
          ["The authored slot types, entry modes, exit occupancy and loan origins agree with the checked signature",
           "Every reachable abstract return satisfies that signature and the local disposal obligations"]
          ["Resolved Surface signature and annotated Core control flow", "No concrete execution claim"]
    let rows := fun e o => ("sourceContract",sig) :: pair e o
    let owned := if (Frame.unpack? s q).isSome then
      proved ["Frame.Unpack.run"]
        ["Unpacking transfers the exact field, vacates its container and preserves their declared loan parent",
         "The procedure succeeds with the authored occupancy and unchanged memory"]
        ["Declared input arity and occupancy, the source product holds one value borrowed from its parent",
         "At least two Reference steps"]
      else ownership graph q.decl.name checks true
    if let .ok c := s.expression input then
      if let .ok cert := Expression.certify (c.concrete named) q then return rows (expressions cert) owned
    match Frame.certify s input graph named q with
    | .ok _ => return rows control owned
    | .error e => return rows (fail e) owned

private def selection (packageInput : Bool) (src : Selection.Inputs) (input graph : Checked) (named : Selection.Names)
    (q : CheckedProc) : Value :=
  match Selection.validate src input graph named q.decl.name with
  | .error e => unsupported q.decl e
  | .ok _ => proved (["Selection.Validation.entry","Selection.Validation.call",
        "Selection.Validation.callback","Selection.Validation.key","Selection.Validation.derived",
        "Selection.Validation.reference","Selection.Validation.run"] ++
        if packageInput then ["Selection.Validation.package","Selection.Validation.opaqueBinding"]
        else ["Selection.Validation.definition"])
      ["Reached workers preserve method selection, type arguments, declared loan origins, literal bytes and callbacks",
       "Derived key operations follow the ordered field recipes. External bindings retain their declarations",
       "The instantiated input and linked graphs admit the same finite outcomes, memory and provider state in both directions"]
      ["Checked input declarations, method rows and the structural key library",
       "The same provider oracle on both sides. Instruction counts and fault locations may differ"]

abbrev Reader := (graph : Checked) → Selection.Names → (q : CheckedProc) →
  ProofReport.EntryChecks graph q.decl.name → List (String × Value)

private def claims (packageInput : Bool) (sources : Sources) (src : Selection.Inputs)
    (input : Checked) : Reader := fun graph named q checks =>
  if q.decl.params.isEmpty && !q.decl.isMethod && q.decl.nativeLeaf.isNone then
    ("selectedLink",selection packageInput src input graph named q) ::
      sourceClaims (sources q.decl.name) input graph named q checks
  else
    let no := unsupported q.decl "requires a concrete local procedure"
    [("sourceEvaluation",no),("sourceOwnership",no),("selectedLink",no)]

def report (files : Option Source.Files) (input : Checked) : Reader :=
  let sources := files.elim (fun _ => .error "Surface syntax was not retained") (fileSources · input)
  claims false sources (Selection.standalone input) input

def reportPackage (units : List Package.Unit) (sources : List Package.Admitted) (input : Checked) : Reader :=
  claims true (packageSources sources input) (Selection.packages units) input

def reportLink (before after : Checked) (rename : Link.Renaming) (entry : String) : Result Value := do
  let q ← before.procedure entry
  match Move.certify before after rename entry with
  | .error e => return unsupported q.decl e
  | .ok _ =>
    return proved ["Move.Certificate.target","Move.Certificate.key","Move.Certificate.run","Move.Certificate.provider"]
      ["Rechecking the moved entry preserves selected typed targets, frame ownership, and Reference execution"]
      ["Proposed procedure renaming, unchanged nominal types and the same provider oracle", "Fault locations may differ"]

end Vive.Compiler.Correspondence
