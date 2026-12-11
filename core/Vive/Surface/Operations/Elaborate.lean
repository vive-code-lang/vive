-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations.Continuation

/-! Number the exposed slots and render the checked continuations as a Core unit. -/
namespace Vive.Surface.Operations

open Lean

namespace Plan

private def Line.render (frame : Frame) : Line → String
  | .label text => text
  | .instruction ops => "  " ++ String.intercalate " " (ops.map fun
      | .text text => text
      | .slot name => frame.id name)

private def report (c : Context) (b : Build) (results : Array String) : Json × Option Json :=
  let s := c.parsed
  let common := [
    ("public", toJson false), ("source_target", toJson s.target.text),
    ("bound_literals", Json.mkObj (s.literals.toList.map fun (t,v) => (t.text,toJson v.toNat))),
    ("cleanup", toJson "no synthesized trap, cancellation, wait or finalizer")]
  let metadata := fun fields => Json.mkObj (common ++ fields)
  match s.form with
  | .literal =>
    (metadata [("transport", toJson "private flat Core exits; no scalar Result tag, stored product or host grant")], none)
  | .branch | .tree =>
    let identity := [(true,s.ok),(false,s.err)].filterMap fun (edge,body) =>
      if body.isNone then some (edgeName edge) else none
    let fields := if c.tree then [("result_fields", toJson results)] else []
    (metadata (fields ++ [
      ("admission", toJson s.form.profile), ("source_form", toJson "continuation"),
      ("identity_forwarded_exits", toJson identity),
      ("raw_words", toJson "private Core words; no Surface arithmetic or numeric-domain conversion"),
      ("transport", toJson "private flat Core exits; no stored product or host grant")]), none)
  | .lexical =>
    let extra := s.extra.map fun i => Json.mkObj [
      ("name", toJson i.name.text), ("operation", toJson i.operation),
      ("formal", toJson i.formal), ("anchor", toJson i.anchor.text)]
    let inputs := s.extra.map fun i => (location c.source i.name).setObjVal! "name" (toJson i.name.text)
    let sites := Json.mkObj [("calls", toJson b.callLocations), ("inputs", toJson inputs)]
    (metadata [
      ("admission", toJson s.form.profile), ("source_form", toJson "lexical continuation"),
      ("extra_inputs", toJson extra), ("resolved_calls", toJson b.calls), ("result_fields", toJson results),
      ("limits", toJson "One private standalone unit; no stored outcome, provider-behavior freshness or host grant.")], some sites)

/-- The materialized unit retains its exact authored body and signature resolver. -/
def render (c : Context) (frame : Frame) (entry : Live) (b : Build) :
    Except String {u : Unit // u.authored = c.parsed ∧ u.signatures = c.resolve} := do
  let ⟨source,s,signature,initial,_,_,named,_⟩ := c
  let origin := c.origin
  let (some (yes,_), some (no,_)) := (b.ok,b.err)
    | sourceError source s.form s.name "PLAN" "the unit must declare both complete outer exits"
  let inputs := (initial.roles.filter (fun r => entry.contains r.name)).map (·.name) ++ s.extra.map (·.name.text)
  let results := if s.form == .lexical then ((b.frame.slots.filter (fun r => !frame.indices.contains r.name &&
    r.coreType == "word" && (yes.contains r.name || no.contains r.name))).map (·.name)).toList.mergeSort.toArray else named
  -- The external frame fixes input and result order first. Local roles are then numbered
  -- in declaration order, independently of which continuation first produced a result.
  let finalFrame := if s.form != .lexical then b.frame else Id.run do
    let mut ordered := frame
    for name in results do ordered := ordered.add ((b.frame.slot? name).get!)
    for slot in b.frame.slots do
      unless ordered.indices.contains slot.name do ordered := ordered.add slot
    return ordered
  let order := if s.form == .literal then initial.roles.map (·.name) else
    inputs ++ results ++ (if s.form == .branch || s.form == .tree then b.locals else #[]) ++
      (if s.form == .branch then initial.roles.map (·.name) else #[]) ++ finalFrame.slots.map (·.name)
  let mut roles := #[]
  let mut exposed : Live := {}
  for n in order do
    if exposed.contains n || !(entry.contains n || yes.contains n || no.contains n) then continue
    exposed := exposed.insert n
    let slot := (b.frame.slot? n).get!
    roles := roles.push ⟨n,slot.coreType,slot.anchor,entry.contains n,yes.contains n,no.contains n⟩
  let frameSig : Signature := ⟨initial.target,initial.root,roles⟩
  let typed := fun (x : Slot) (vacant : Bool) =>
    finalFrame.id x.name ++ (if vacant then "?:" else ":") ++ x.coreType ++ (x.anchor.map ("@"++finalFrame.id ·) |>.getD "")
  let fields := roles.map fun f => typed ((b.frame.slot? f.name).get!) (!f.entry)
  let exitSlots := fun (edge : Bool) => (roles.filter (·.live edge)).toList.map (finalFrame.id ·.name)
  let header := String.intercalate " " (["private","proc","surface_"++s.name.text,"in"] ++ fields.toList ++ ["ok"] ++ exitSlots true ++ ["err"] ++ exitSlots false)
  let mut lines := #[⟨header,origin⟩]
  let locals := (finalFrame.slots.filter (fun x => !exposed.contains x.name)).map (typed · false)
  if !locals.isEmpty then lines := lines.push ⟨"  locals " ++ String.intercalate " " locals.toList,origin⟩
  lines := lines ++ b.lines.map fun (site,line) => ⟨line.render finalFrame,site⟩
  lines := lines.push ⟨"end",origin⟩
  let (metadata,locations) := report c b results
  return ⟨⟨s.name,source,frameSig,lines,metadata,locations,s,signature⟩,rfl,rfl⟩

end Plan

/-- A single operation program may change the output frame of the initial call. Slots in an
    outer exit are discovered by complete path agreement, independent of return-list order. -/
def elaborate (source : String) (s : Syntax) (resolve : Resolve) (reserved : String → Bool) : Except String Unit := do
  let c ← Plan.selectProvider source s resolve reserved
  let (frame,entry) ← Plan.inputFrame c
  let (_,b) ← (Plan.bodies entry).run c {frame}
  return (← Plan.render c frame entry b).val

end Vive.Surface.Operations
