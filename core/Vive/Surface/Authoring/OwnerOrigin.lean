-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Declarations
import Vive.Core.WrittenSlots
import Vive.Surface.Driver.Fingerprint
import Vive.Surface.Frontend

namespace Vive.Surface.Authoring.OwnerOrigin
open Lean

private inductive Cell where
  | input (home : Nat)
  | variant (tag : Nat) (owner : Option Nat)
  | unknown
  deriving Inhabited

private def Cell.input? : Cell → Option Nat
  | .input i => some i
  | _ => none

private def successor (op : Core.Op) (ok : Bool) (wantTag field : Nat)
    (row : Array Cell) : Array Cell :=
  match op with
  | .move source dest => (row.set! source .unknown).set! dest row[source]!
  | .inject dest tag fields =>
    let owner := if tag == wantTag then (fields[field]?).bind fun src => row[src]!.input? else none
    (fields.foldl (fun state src => state.set! src .unknown) row).set! dest (.variant tag owner)
  | .call .. => row.map fun _ => .unknown
  | _ => match Core.Range.writtenSlots ok op with
    | some homes => homes.foldl (fun state home => state.set! home .unknown) row
    | none => row.map fun _ => .unknown

-- Do not join path histories here: a known origin for another constructor
-- cannot rule out an untracked origin for the selected constructor.
private def trace (p : Core.CheckedProc) (result wantTag field : Nat) : Except String Nat := do
  let slots := p.decl.slots.length
  unless result < slots do throw "provider result outside the frame"
  unless p.code.size ≤ 128 && slots ≤ 64 do throw "provider graph budget"
  let start := (Array.range slots).map fun i => if p.occupiedAt 0 i then Cell.input i else .unknown
  let mut pending := [(0,start)]
  let mut visits := 0
  let mut answer := none
  while true do
    let (pc,row) :: rest := pending | break
    pending := rest
    if visits == 256 then throw "provider path budget"
    visits := visits + 1
    let some instr := p.code[pc]? | throw "missing checked provider instruction"
    match instr with
    | .ret true =>
      let .variant tag owner := row[result]! | throw "unknown success result constructor"
      if tag == wantTag then
        let some i := owner | throw "selected payload origin is not established"
        if answer.any (· != i) then throw "selected payload can carry distinct inputs"
        answer := some i
    | .ret false | .fault => pure ()
    | _ =>
      for (dst,edge) in instr.edges (none : Option (Core.Op × Bool)) (fun op ok => some (op,ok)) do
        if dst ≤ pc then throw "provider backedge"
        let next := edge.elim row fun (op,ok) => successor op ok wantTag field row
        pending := (dst,next) :: pending
  let some origin := answer | throw "no supported success path for the selected constructor"
  return origin

private def sameSite (x y : Site) := x.ordinal == 0 && y.ordinal == 0 && x.key == y.key

private structure Selection where
  call : Expr
  callee : Token
  actuals : Array Expr
  tag : Token
  field : Nat
  payload : Token

/-- Only a direct statement match or an immediately preceding value binding
    in the same block can establish this match-to-invocation relation. -/
private def select (caller : CheckedFunction) (payload : Site) : Except String Selection := do
  let .function {body := .statements body, ..} := caller.decl.value
    | throw "expected an authored statement body"
  let mut work : List (Array Stmt) := [body]
  let mut hits := #[]
  let mut visits := 0
  while true do
    let block :: rest := work | break
    work := rest
    let mut previous := none
    for statement in block do
      if visits == 128 then throw "source statement budget"
      visits := visits + 1
      match statement with
      | .matchValue _ value arms =>
        let call := match previous,value with
          | some (binding,init),.name use =>
            if (caller.origins[use.toSite.key]?).any (fun (t : Token) => sameSite t.toSite binding) then init else value
          | _,_ => value
        for (tag,fields,body) in arms do
          work := body :: work
          for (token,i) in fields.zipIdx do
            if sameSite token.toSite payload then
              let .call callee actuals := call | throw "selected payload is not from a direct call or adjacent call binding"
              hits := hits.push ⟨call,callee,actuals,tag,i,token⟩
      | .branch _ yes no => work := yes :: no :: work
      | _ => pure ()
      previous := match statement with
        | .bind token _ init => some (token.toSite,init)
        | _ => none
  let #[result] := hits | throw "select one authored payload declaration"
  return result

private def siteJson (t : Token) : Json :=
  Json.mkObj [("name",toJson t.text),("line",toJson t.line),("column",toJson t.column)]

private def inspect (checked : CheckedModule) (plans : Std.HashMap String Provider.CallPlan)
    (catalog : Provider.Catalog) (provider : Core.Checked) (functionName : String)
    (actualSite payloadSite : Site) : Except String Json := do
  let some f := checked.functions.find? (·.decl.name.text == functionName)
    | throw "unknown checked caller"
  let selected ← select f payloadSite
  let some info := f.exprs[selected.call.site.key]? | throw "missing checked call"
  let some (.procedure name) := info.call | throw "selected expression is not a checked procedure call"
  let some decl := checked.functions.find? (·.decl.name.text == name) | throw "missing checked prototype"
  let .function fn := decl.decl.value | throw "missing checked prototype"
  unless fn.body matches .signature | .provider .. do throw "expected a provider prototype"
  unless !decl.decl.isPublic && decl.path == f.path do throw "expected a same-module private prototype"
  let some plan := plans[name]? | throw "missing checked provider plan"
  let some stored := plan.stored | throw "expected a stored provider variant"
  unless !stored.copyable do throw "expected an owning variant"
  let some output := plan.formals[stored.slot]? | throw "missing checked Core result formal"
  unless !output.entry && output.ok && !output.err && output.ty == stored.ty do
    throw "the stored result must be published only on Core success"
  let some (arg,actualIndex) := selected.actuals.zipIdx.find? (fun (arg,_) => sameSite arg.site actualSite)
    | throw "selected actual is not an argument of the matched call"
  let .name actual := arg | throw "expected a named taking actual"
  let some param := fn.params[actualIndex]? | throw "missing checked Source parameter"
  unless param.mode == .take do throw "selected actual is not a taking argument"
  let some sourceHome := f.origins[actual.toSite.key]? | throw "missing lexical origin of taking actual"
  let some actualType := f.bindings[actual.toSite.key]? | throw "missing taking actual type"
  let some payloadType := f.bindings[selected.payload.toSite.key]? | throw "missing selected payload type"
  let .named nominal := payloadType | throw "selected payload is not an owner"
  let some (some finalizer) := checked.types.resources[nominal]? | throw "missing nominal finalizer"
  unless actualType == payloadType do throw "taking actual and payload have different nominal duties"
  let some formalIndex := plan.inputs[actualIndex]? | throw "missing Source-to-Core actual mapping"
  let some formal := plan.formals[formalIndex]? | throw "missing checked Core formal"
  unless formal.entry && !formal.ok && !formal.err && !Provider.hasLoan formal do
    throw "the selected Core formal must transfer on both exits"
  let .named record [] := stored.ty | throw "expected a non-generic concrete Core variant"
  let coreVariant ← catalog.findNominal record
  let tag := selected.tag.tagName
  let some ((_,fields),ordinal) := coreVariant.alternatives.toArray.zipIdx.find? (fun ((n,_),_) => n == tag)
    | throw "missing Core constructor for checked Source arm"
  unless fields[selected.field]? == some formal.ty do throw "checked Core payload has a different carrier"
  let p ← provider.procedure plan.callee
  let origin ← trace p stored.slot ordinal selected.field
  let some originFormal := plan.formals[origin]? | throw "origin is not a Core input formal"
  let some (_,sourceIndex) := plan.inputs.zipIdx.find? (fun (target,_) => target == origin)
    | throw "origin has no checked Source taking actual"
  unless (fn.params[sourceIndex]?).any (·.mode == .take) &&
      (decl.params[sourceIndex]?).any (fun (_,ty) => ty == payloadType) &&
      originFormal.ty == formal.ty &&
      originFormal.entry && !originFormal.ok && !originFormal.err && !Provider.hasLoan originFormal do
    throw "origin has a different nominal duty, mode or exit mapping"
  let some (.name originActual) := selected.actuals[sourceIndex]?
    | throw "origin is not a named taking actual"
  let some originHome := f.origins[originActual.toSite.key]? | throw "missing lexical origin of returned duty"
  return Json.mkObj [("status",if origin == formalIndex then "same-input" else "other-input"),
    ("function",toJson functionName),("source",toJson f.path),
    ("call",siteJson selected.callee),("actual",siteJson actual),("binding",siteJson sourceHome),
    ("originActual",siteJson originActual),("originBinding",siteJson originHome),
    ("formal",toJson formal.name),("originFormal",toJson originFormal.name),
    ("nominal",toJson nominal),("finalizer",toJson finalizer),("provider",toJson plan.callee),
    ("exit","success"),("ordinaryRefusalHasPayload",toJson false),
    ("constructor",toJson tag),("field",toJson selected.field),("payload",siteJson selected.payload)]

/-- Inspect a single paired admission. Results name the captured sources;
    they make no claim about edits after the final disk checks. -/
def query (source library : System.FilePath) (functionName : String) (actual payload : Site) : IO Json := do
  let files ← Source.load library
  let program ← IO.ofExcept (Compiler.fromFiles files)
  let catalog := Provider.Catalog.ofInterface (← IO.ofExcept (Core.Declarations.ofFiles files))
  let graph ← ModuleGraph.load source (standalone := true)
  let frontend ← IO.ofExcept (Frontend.admit graph (some catalog))
  let result := match inspect frontend.checked frontend.providers catalog program functionName actual payload with
    | .ok result => result
    | .error why => Json.mkObj [("status","unsupported"),("reason",toJson why)]
  let providerSnapshot := files.sourceTexts
  let sourceSnapshot := graph.modules.map fun u => (u.path,u.source)
  let current ← Source.load library
  unless current.sourceTexts == providerSnapshot && current.aliases == files.aliases do
    throw (IO.userError "Core provider changed during inspection")
  unless ← graph.unchanged do throw (IO.userError "Surface source changed during inspection")
  let result := result.setObjVal! "sourceSnapshot" (toJson (Driver.apiFingerprint (toJson sourceSnapshot)))
  return result.setObjVal! "providerSnapshot" (toJson (Driver.apiFingerprint (toJson (providerSnapshot,files.aliases))))

end Vive.Surface.Authoring.OwnerOrigin
