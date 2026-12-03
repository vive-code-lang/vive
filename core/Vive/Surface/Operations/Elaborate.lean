-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations.Frame
import Vive.Surface.Operations.Diagnostics

namespace Vive.Surface.Operations

open Lean

namespace Plan

structure Context where
  source : String
  parsed : Syntax
  resolve : Resolve
  initial : Signature
  initialNames : Live
  hidden : Live
  namedResults : Array String
  tree : Bool

inductive Operand where
  | text (value : String)
  | slot (name : String)
  deriving Inhabited

private instance : Coe String Operand := ⟨.text⟩

inductive Line where
  | label (text : String)
  | instruction (words : List Operand)
  deriving Inhabited

private def Line.render (frame : Frame) : Line → String
  | .label text => text
  | .instruction ops => "  " ++ String.intercalate " " (ops.map fun
      | .text text => text
      | .slot name => frame.id name)

structure Build where
  frame : Frame
  lines : Array (Token × Line) := #[]
  locals : Array String := #[]
  returns : Array (Option (Live × Token)) := #[none,none]
  calls : Array Json := #[]
  callLocations : Array Json := #[]
  serial : Nat := 0
  deriving Inhabited

abbrev M := ReaderT Context (StateT Build (Except String))

private def diagnostic (form : Form) (part : String) := match form with
  | .literal => "S_OPERATION"
  | .branch => if part == "SCOPE" then "S_BODY_SCOPE" else "S_BODY_PLAN"
  | .tree => "S_TREE_" ++ part
  | .lexical => "S_LEX_" ++ part

def problem (at_ : Token) (part why : String) : M α := do
  let c ← read
  liftM <| failAt c.source at_.toSite (diagnostic c.parsed.form part) why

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

private def edgeName (yes : Bool) := if yes then "ok" else "err"

private def location (source : String) (t : Token) := Json.mkObj <|
  [("line",toJson t.line),("column",toJson t.column)] ++ (if source.isEmpty then [] else [("source",toJson source)])

private def finish (t : Token) (edge : Bool) (names : Array String) (live : Live) : M PUnit := do
  let c ← read
  let expected := live.erase c.initial.root
  unless names.size == expected.size && live.contains c.initial.root &&
      Live.same expected (Std.HashSet.ofList names.toList) do
    problem t "RETURN" s!"return every live nonroot role exactly once; live: {String.intercalate ", " (Live.sorted expected)}"
  let idx := if edge then 0 else 1
  if let some (prev,site) := (← get).returns[idx]! then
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
  else modify fun b => {b with returns := b.returns.set! idx (some (live,t))}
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
  let provided := Std.HashMap.ofList (args.toList.map fun (f,a) => (f.text,a.text))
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

private def beginCall (site : Token) (sig : Signature) (names : Array String) (initial : Bool) (both := false) : M (String × String) := do
  let c ← read
  let (yes,no) ← match c.parsed.form with
    | .literal => pure ("completed","refused")
    | .branch => pure ("branch_ok","branch_err")
    | _ => do let label ← fresh "tree_"; pure (label++"_ok",label++"_err")
  if initial && sig.target != c.initial.target then problem site "BIND" "initial operation differs from the declared provider"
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
  let (okLabel,errLabel) ← beginCall t callee names false both.isSome
  return (yes,no,okLabel,errLabel)

def endOfBody (rest : List Action) : M PUnit := do
  if let act :: _ := rest then
    let c ← read
    problem act.site (if c.parsed.form == .branch then "BIND" else "SCOPE") "no action may follow a terminal return or call"

private theorem array_actions (ts : Array Action) : sizeOf ts = 1 + sizeOf ts.toList := by cases ts; simp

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
  all_goals (try simp only [array_actions]) <;> omega

private partial def resultNames (acts : Array Action) (found : Live := {}) : Live := Id.run do
  let mut out := found
  for action in acts do match action with
    | .finish _ _ vs => for (name,_) in vs do if let some t := name then out := out.insert t.text
    | .call _ _ yes no _ =>
      out := resultNames yes out
      if let some bad := no then out := resultNames bad out
    | _ => pure ()
  return out

def sourceError (source : String) (form : Form) (t : Token) (part why : String) : Except String α :=
  failAt source t.toSite (diagnostic form part) why

def selectProvider (source : String) (s : Syntax) (resolve : Resolve) (reserved : String → Bool) : Except String Context := do
  let ["core",name] := s.target.text.splitOn "." | sourceError source s.form s.target "SCOPE" "select one checked Core operation"
  if s.name.text == "core" || s.name.text == "export" || reserved ("surface_"++s.name.text) then
    sourceError source s.form s.name "SCOPE" "private unit name collides with a reserved/provider procedure"
  let initial ← (resolve name).mapError (fun e => s!"{source}:{s.target.line}:{s.target.column}: {diagnostic s.form (if s.form == .lexical then "BIND" else if s.form == .tree then "BIND" else "SCOPE")}: {e}")
  let hidden : Live := Std.HashSet.ofList (s.literals.toList.map (·.1.text))
  if hidden.size != s.literals.size || !initial.roles.all (fun r =>
        (r.coreType == "word") == hidden.contains r.name && (!hidden.contains r.name || (r.entry && r.ok && r.err))) ||
      hidden.size != (initial.roles.filter (·.coreType == "word")).size then
    sourceError source s.form s.target (if s.form == .lexical then "INPUT" else if s.form == .tree then "BIND" else "SCOPE") "bind every retained word input and no resource role"
  let named := (Live.sorted (resultNames (s.ok.getD #[]))).toArray
  let initialNames := Std.HashSet.ofList (initial.roles.toList.map (·.name))
  return ⟨source,s,resolve,initial,initialNames,hidden,named,s.form == .tree || s.form == .lexical⟩

private def Context.origin (c : Context) := if c.tree then c.parsed.target else c.parsed.name

def inputFrame (c : Context) : Except String (Frame × Live) := do
  let ⟨source,s,resolve,initial,_,hidden,named,_⟩ := c
  let mut frame : Frame := {}
  let mut entry : Live := {}
  -- Number the primary root before the dependent slots that refer to it.
  let ordered := if c.tree then (initial.roles.filter (·.name == initial.root)) ++
    (initial.roles.filter (·.name != initial.root)) else initial.roles
  for f in ordered do
    frame := frame.add ⟨f.name,f.coreType,f.anchor⟩
    if f.entry && !hidden.contains f.name then entry := entry.insert f.name
  for input in s.extra do
    let role ← (resolve input.operation >>= fun op => do
      let some f := op.roles.find? (·.name == input.formal) | throw "selector must name a checked incoming formal"
      if !f.entry || f.name == op.root then throw "select a nonroot incoming formal"
      if f.anchor.isNone || input.anchor.text != initial.root then throw "additional input must bind the exact retained root"
      return f).mapError fun e => s!"{source}:{input.name.line}:{input.name.column}: S_LEX_INPUT: {e}"
    if frame.indices.contains input.name.text then sourceError source s.form input.name "INPUT" "additional input shadows a frame role"
    frame := frame.add ⟨input.name.text,role.coreType,some initial.root⟩
    entry := entry.insert input.name.text
  for n in named do
    if frame.indices.contains n then sourceError source s.form s.name "BIND" "result destination cannot shadow a provider role"
    frame := frame.add ⟨n,"word",none⟩
  return (frame,entry)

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
    if let some (_,v) := s.literals.find? (fun (n,_) => n.text == f.name) then
      instr origin ["set",.slot f.name,toString v.toNat]
  let names := initial.roles.map (·.name)
  let fullEntry := hidden.fold (fun a n => a.insert n) entry
  let (yes,no) ← advance s.target initial names fullEntry
  let clean := fun (live : Live) => live.filter (!hidden.contains ·)
  dependency s.target initial names entry (clean yes) (clean no) #[] s.literals
  let (good,bad) ← beginCall origin initial names true
  branch true good (clean yes) s.ok
  branch false bad (clean no) s.err

private def renderWithSource (c : Context) (frame : Frame) (entry : Live) (b : Build) :
    Except String {u : Unit // u.authored = c.parsed ∧ u.signatures = c.resolve} := do
  let ⟨source,s,signature,initial,_,_,named,_⟩ := c
  let origin := c.origin
  let some (yes,_) := b.returns[0]! | sourceError source s.form s.name "PLAN" "the unit must declare both complete outer exits"
  let some (no,_) := b.returns[1]! | sourceError source s.form s.name "PLAN" "the unit must declare both complete outer exits"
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
  let identity := [(true,s.ok),(false,s.err)] |>.filterMap fun (edge,body) => if body.isNone then some (edgeName edge) else none
  let mut metadata := Json.mkObj [("public",toJson false),("source_target",toJson s.target.text),
    ("bound_literals",Json.mkObj (s.literals.toList.map fun (t,v) => (t.text,toJson v.toNat))),
    ("cleanup",toJson "no synthesized trap, cancellation, wait or finalizer")]
  if s.form != .literal then
    let extra := s.extra.map fun i => Json.mkObj [("name",toJson i.name.text),("operation",toJson i.operation),
                                                  ("formal",toJson i.formal),("anchor",toJson i.anchor.text)]
    metadata := metadata.mergeObj <| Json.mkObj ([("admission",toJson s.form.profile),
      ("source_form",toJson (if s.form == .lexical then "lexical continuation" else "continuation"))] ++
      (if s.form == .lexical then [("extra_inputs",toJson extra),("resolved_calls",toJson b.calls),
        ("limits",toJson "One private standalone unit; no stored outcome, provider-behavior freshness or host grant.")] else
        [("identity_forwarded_exits",toJson identity),("raw_words",toJson "private Core words; no Surface arithmetic or numeric-domain conversion")]) ++
      (if c.tree then [("result_fields",toJson results)] else []))
  if s.form != .lexical then
    metadata := metadata.setObjVal! "transport" (toJson (if s.form == .literal then "private flat Core exits; no scalar Result tag, stored product or host grant" else "private flat Core exits; no stored product or host grant"))
  let locations := if s.form != .lexical then none else
    some (Json.mkObj [("calls",toJson b.callLocations),("inputs",toJson (s.extra.map fun i =>
      (location source i.name).setObjVal! "name" (toJson i.name.text)))])
  return ⟨⟨s.name,source,frameSig,lines,metadata,locations,s,signature⟩,rfl,rfl⟩

def render (c : Context) (frame : Frame) (entry : Live) (b : Build) : Except String Unit :=
  (renderWithSource c frame entry b).map Subtype.val

private theorem nextOk {x : Except String α} {f : α → Except String β} (hit : x.bind f = .ok v) :
    ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error _ => contradiction
  | ok a => exact ⟨a,rfl,hit⟩

private theorem retained {reserved : String → Bool}
    (h : selectProvider path op resolve reserved = .ok c) : c.parsed = op ∧ c.resolve = resolve := by
  unfold selectProvider at h
  split at h
  · dsimp only at h
    split at h
    · cases h
    · obtain ⟨_,_,h⟩ := nextOk h
      obtain ⟨_,_,h⟩ := nextOk h
      split at h
      · cases h
      · cases h; exact ⟨rfl,rfl⟩
  · cases h

private theorem rendered (built : render c frame entry b = .ok u) :
    u.authored = c.parsed ∧ u.signatures = c.resolve := by
  unfold render at built
  cases h : renderWithSource c frame entry b with
  | error _ => simp [h,Except.map] at built
  | ok v =>
    simp only [h,Except.map,Except.ok.injEq] at built
    exact built ▸ v.property

end Plan

/-- A single operation program may change the output frame of the initial call. Slots in an
    outer exit are discovered by complete path agreement, independent of return-list order. -/
def elaborate (source : String) (s : Syntax) (resolve : Resolve) (reserved : String → Bool) : Except String Unit := do
  let c ← Plan.selectProvider source s resolve reserved
  let (frame,entry) ← Plan.inputFrame c
  let (_,b) ← (Plan.bodies entry).run c {frame}
  Plan.render c frame entry b

theorem elaborate_source {reserved : String → Bool} (result : elaborate source s resolve reserved = .ok u) :
    u.authored = s ∧ u.signatures = resolve := by
  obtain ⟨ctx,selected,rest⟩ := Plan.nextOk result
  obtain ⟨⟨frame,entry⟩,_,rest⟩ := Plan.nextOk rest
  obtain ⟨⟨_,body⟩,_,rendered⟩ := Plan.nextOk rest
  obtain ⟨orig,defs⟩ := Plan.retained selected
  obtain ⟨input,provided⟩ := Plan.rendered rendered
  exact ⟨input.trans orig, provided.trans defs⟩

end Vive.Surface.Operations
