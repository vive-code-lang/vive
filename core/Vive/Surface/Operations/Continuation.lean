-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Surface.Operations.Plan
import Vive.Surface.Operations.Diagnostics

/-! Track live roles through each call, local action and ordinary exit. -/
namespace Vive.Surface.Operations.Plan

open Lean

private instance : Coe String Operand := ⟨.text⟩

private def emit (at_ : Token) (text : String) : M PUnit :=
  modify fun b => {b with lines := b.lines.push (at_,.label text)}

private def instr (at_ : Token) (words : List Operand) : M PUnit :=
  modify fun b => {b with lines := b.lines.push (at_,.instruction words)}

private def fresh (stem : String) : M String := do
  let n := (← get).serial
  modify fun b => {b with serial := n+1}
  return stem ++ toString n

private def declare (t : Token) (name ty : String) (anchor : Option String := none) : M PUnit := do
  let c ← read
  if c.hidden.contains name then problem t "BIND" "cannot capture a hidden literal operand"
  let frame := (← get).frame
  if let some old := frame.slot? name then
    unless old.coreType == ty && old.anchor == anchor do
      problem t "BIND" s!"{name}: frame type or exact anchor differs"
  else
    modify fun b => {b with frame := b.frame.add ⟨name,ty,anchor⟩}

private def liveSlot (t : Token) (live : Live) (part : String) : M Slot := do
  unless live.contains t.text do problem t part s!"unavailable role {t.text}"
  let some slot := (← get).frame.slot? t.text | problem t part s!"unknown role {t.text}"
  return slot

private def finish (t : Token) (edge : Bool) (names : Array String) (live : Live) : M PUnit := do
  let c ← read
  let expected := live.erase c.initial.root
  unless names.size == expected.size && live.contains c.initial.root &&
      Live.same expected (Std.HashSet.ofList names.toList) do
    problem t "RETURN" s!"return every live nonroot role exactly once; live: {String.intercalate ", " (Live.sorted expected)}"
  let b ← get
  if let some (prev,site) := if edge then b.ok else b.err then
    unless prev.same live do
      let why := s!"outer {edgeName edge} frame differs from return at {site.line}:{site.column}"
      if c.parsed.form != .tree then problem t "RETURN" why
      let frame := (← get).frame
      let diff := fun (s : Live) (other : Live) => (Live.sorted (s.filter (!other.contains ·))).filterMap fun n => do
        let slot ← frame.slot? n
        return Json.mkObj [("name",toJson n),("core_type",toJson slot.coreType),("anchor",toJson slot.anchor)]
      let details := Json.mkObj [("kind","outer-exit-frame-mismatch"),("exit",toJson (edgeName edge)),
        ("previous_return",location c.source site),("only_previous",toJson (diff prev live)),("only_here",toJson (diff live prev))]
      liftM <| (failAt c.source t.toSite "S_TREE_RETURN" why).mapError (Diagnostics.withDetails · details)
  else
    let result := some (live,t)
    set (if edge then {b with ok := result} else {b with err := result})
  instr t ["return",edgeName edge]

private def identityExit (t : Token) (edge : Bool) (live : Live) : M PUnit := do
  let root := (← read).initial.root
  finish t edge ((Live.sorted (live.erase root)).toArray) live

def operation (token : Token) : M Signature := do
  let c ← read
  let target ← match token.text.splitOn "." with
    | ["core",n] => pure n
    | [n] => do
      if n == c.parsed.name.text then problem token "SCOPE" "qualify the checked Core provider operation"
      pure n
    | _ => problem token "SCOPE" "select an operation in the checked Core provider"
  match c.resolve target with
  | .ok s => return s
  | .error e => problem token "BIND" e

/-- Resolve roles against this actual incoming frame. An omitted borrow can bind only its
    original root; an inferred duty must be unique in the current live set. -/
private def actuals (t : Token) (s : Signature) (args : Array (Token × Token)) (live : Live) : M (Array String) := do
  let c ← read
  for (formal,_) in args do
    unless s.roles.any (·.name == formal.text) do problem t "BIND" s!"unknown explicit callee formal {formal.text}"
  let provided := Analysis.toMapArray args fun (f,a) => (f.text,a.text)
  let mut names := #[]
  for f in s.roles do
    let anchor := f.anchor.map fun _ => c.initial.root
    let name ← if f.name == s.root then do
        unless provided[f.name]?.all (· == c.initial.root) do problem t "BIND" "nested calls retain the exact initial root"
        pure c.initial.root
      else if let some name := provided[f.name]? then do
        if f.entry && !(← get).frame.indices.contains name then problem t "BIND" s!"cannot invent an incoming role: {name}"
        pure name
      else if f.entry then do
        if f.coreType == "word" then problem t "BIND" s!"{f.name}: word inputs require explicit bindings"
        let candidates := (← get).frame.slots.filter fun x => live.contains x.name && x.coreType == f.coreType && x.anchor == anchor
        if candidates.size != 1 then problem t "BIND" s!"{f.name}: omitted input requires exactly one matching live role"
        pure candidates[0]!.name
      else pure f.name
    if c.namedResults.contains name then problem t "BIND" "a named result may be initialized only on return"
    declare t name f.coreType anchor
    names := names.push name
  return names

private def advance (site : Token) (sig : Signature) (args : Array String) (live : Live) : M (Live × Live) := do
  let mut seen : Live := {}
  let mut yes := live
  let mut no := live
  for (f,name) in sig.roles.zip args do
    if seen.contains name then problem site "BIND" "operation roles require distinct actual slots"
    seen := seen.insert name
    unless live.contains name == f.entry do problem site "BIND" s!"{f.name}: actual entry occupancy disagrees"
    yes := if f.ok then yes.insert name else yes.erase name
    no := if f.err then no.insert name else no.erase name
  return (yes,no)

private def namedReturn (at_ : Token) (edge : Bool) (values : Array (Option Token × Token)) (live : Live) : M PUnit := do
  let c ← read
  let mut live := live
  let mut names := #[]
  let mut assigned : Live := {}
  for (dest,src) in values do
    if let some field := dest then
      unless edge && c.namedResults.contains field.text && !assigned.contains field.text do
        problem field "RETURN" "bind each declared success result exactly once"
      if live.contains field.text then problem field "RETURN" "result destination is already occupied"
      let id := Operand.slot field.text
      if src.text.front.isDigit then
        instr src ["set",id,src.text]
      else
        let slot ← liveSlot src live "RETURN"
        unless slot.coreType == "word" && !c.namedResults.contains slot.name do problem src "RETURN" "named result requires a live source word"
        instr src ["move",.slot src.text,id]
        live := live.erase src.text
      live := live.insert field.text
      assigned := assigned.insert field.text
      names := names.push field.text
    else
      let slot ← liveSlot src live "RETURN"
      if !c.namedResults.isEmpty && slot.coreType == "word" then problem src "RETURN" "word results require named bindings"
      names := names.push src.text
  if edge && !c.namedResults.all assigned.contains then problem at_ "RETURN" "return must bind every declared success result"
  finish at_ edge names live

private def dependency (t : Token) (sig : Signature) (args : Array String) (before good bad : Live)
    (path : Array Json) (values : Array (Token × UInt64) := #[]) : M PUnit := do
  if (← read).parsed.form != .lexical then return
  let bound := Std.HashSet.ofList args.toList
  let frame := (← get).frame
  let rows := (sig.roles.zip args).map fun (f,n) =>
    Json.mkObj [("formal",toJson f.name),("actual",toJson n),("core_type",toJson f.coreType),
      ("anchor",toJson ((frame.slot? n).bind (·.anchor))),("entry",toJson f.entry),("ok",toJson f.ok),("err",toJson f.err)]
  let data := Json.mkObj [("path",toJson path),("operation",toJson sig.target),("bindings",toJson rows),
    ("bound_literals",Json.mkObj (values.toList.map fun (n,v) => (n.text,toJson v.toNat))),
    ("ambient_before",toJson (Live.sorted (before.filter (!bound.contains ·)))),
    ("ordinary_exits",Json.mkObj [("ok",toJson (Live.sorted good)),("err",toJson (Live.sorted bad))])]
  let at_ := (location (← read).source t).mergeObj (Json.mkObj [("path",toJson path),("operation",toJson sig.target)])
  modify fun b => {b with calls := b.calls.push data, callLocations := b.callLocations.push at_}
  pure ()

private def beginCall (site : Token) (sig : Signature) (names : Array String) (both := false) : M (String × String) := do
  let c ← read
  let (yes,no) ← match c.parsed.form with
    | .literal => pure ("completed","refused")
    | .branch => pure ("branch_ok","branch_err")
    | _ => do let label ← fresh "tree_"; pure (label++"_ok",label++"_err")
  let no := if both then yes else no
  instr site (([.text "call",.text sig.target] : List Operand) ++ names.toList.map Operand.slot ++ [.text "->",.text yes,.text no])
  return (yes,no)

private def localWord (n : Token) (v : UInt64) (live : Live) : M PUnit := do
  let c ← read
  if c.initialNames.contains n.text || c.namedResults.contains n.text || live.contains n.text then
    problem n (if c.parsed.form == .branch then "SCOPE" else "BIND") s!"a local cannot shadow provider role or live slot {n.text}"
  if !(← get).frame.indices.contains n.text then modify fun b => {b with locals := b.locals.push n.text}
  declare n n.text "word"
  instr n ["set",.slot n.text,toString v.toNat]

private def dropRole (t n : Token) (live : Live) : M PUnit := do
  let s ← liveSlot n live "BIND"
  unless ["word","buffer<word>"].contains s.coreType do problem t "BIND" "drop requires a live word or word buffer"
  instr t ["drop",.slot n.text]

private def exchangeRoles (t buffer : Token) (idx : UInt64) (scalar : Token) (edge : Bool) (j : Nat) (live : Live) : M PUnit := do
  let c ← read
  let b ← liveSlot buffer live "BIND"; let w ← liveSlot scalar live "BIND"
  unless b.coreType == "buffer<word>" && w.coreType == "word" do problem t "BIND" "exchange requires a live word buffer and live word"
  let after ← if c.parsed.form == .branch then pure s!"exchange_{edgeName edge}_{j}" else fresh "exchange_"
  instr t ["buffer.exchange",.slot b.name,toString idx.toNat,.slot w.name,"->",after,after]
  emit t (after++":")

def prepareCall (t : Token) (args : Array (Token × Token)) (both : Option Token) (live : Live) (path : Array Json) :
    M (Live × Live × String × String) := do
  let callee ← operation t; let names ← actuals t callee args live
  let (yes,no) ← advance t callee names live
  if let some policy := both then
    unless Live.same yes no do problem policy "POLICY" "both requires identical complete post-call frames"
  dependency t callee names live yes no path
  let (okLabel,errLabel) ← beginCall t callee names both.isSome
  return (yes,no,okLabel,errLabel)

def endOfBody (rest : List Action) : M PUnit := do
  if let act :: _ := rest then
    let c ← read
    problem act.site (if c.parsed.form == .branch then "BIND" else "SCOPE") "no action may follow a terminal return or call"

/-- Build a complete continuation. A terminal action finishes the list,
    while local operations pass the current live frame to the next action. -/
def sequence (acts : List Action) (live : Live) (edge : Bool) (path : Array Json) (j : Nat) (previous : Token) : M PUnit := do
  let c ← read
  let act :: rest := acts | problem previous "RETURN" "each body needs a complete ordinary return"
  let here := path.push (toJson j)
  match act with
  | .localWord n v =>
    localWord n v live
    sequence rest (live.insert n.text) edge path (j+1) n
  | .drop t n =>
    dropRole t n live
    sequence rest (live.erase n.text) edge path (j+1) t
  | .exchange t buffer idx scalar =>
    exchangeRoles t buffer idx scalar edge j live
    sequence rest live edge path (j+1) t
  | .finish t outcome values =>
    namedReturn t (outcome.getD edge) values live
    endOfBody rest
  | .call t args good bad both =>
    let (yes,no,okLabel,errLabel) ← prepareCall t args both live here
    emit t (okLabel++":"); sequence good.toList yes edge (here.push (toJson "ok")) 0 c.parsed.name
    if let some actions := bad then
      emit t (errLabel++":"); sequence actions.toList no edge (here.push (toJson "err")) 0 c.parsed.name
    endOfBody rest
  | .forward t args =>
    let (yes,no,okLabel,errLabel) ← prepareCall t args none live here
    emit t (okLabel++":"); identityExit t true yes
    emit t (errLabel++":"); identityExit t false no
    endOfBody rest
termination_by sizeOf acts
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals (try simp only [sizeOf_actions]) <;> omega

def branch (edge : Bool) (label : String) (live : Live) (acts : Option (Array Action)) : M PUnit := do
  let c ← read
  let origin := c.origin
  emit origin (label++":")
  for f in c.initial.roles do if c.hidden.contains f.name then instr origin ["drop",.slot f.name]
  if let some actions := acts then sequence actions.toList live edge #[toJson (edgeName edge)] 0 c.parsed.name
  else identityExit origin edge live

def bodies (entry : Live) : M PUnit := do
  let c ← read
  let s := c.parsed
  let initial := c.initial
  let hidden := c.hidden
  let origin := c.origin
  for f in initial.roles do
    if let some v := hidden[f.name]? then
      instr origin ["set",.slot f.name,toString v.toNat]
  let names := initial.roles.map (·.name)
  let fullEntry := hidden.fold (fun a n _ => a.insert n) entry
  let (yes,no) ← advance s.target initial names fullEntry
  let clean := fun (live : Live) => live.filter (!hidden.contains ·)
  dependency s.target initial names entry (clean yes) (clean no) #[] s.literals
  let (good,bad) ← beginCall origin initial names
  branch true good (clean yes) s.ok
  branch false bad (clean no) s.err

end Vive.Surface.Operations.Plan
