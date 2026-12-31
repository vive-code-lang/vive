-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.FrameFacts
import Vive.Compiler.Package.Promises.Types
import Vive.Compiler.Package.Promises.Families
import Vive.Compiler.Package.Codec.Provider
import Vive.Compiler.Package.Slices
import Vive.Compiler.Package.Promises.Frame
import Vive.Core.AdmissionInstances
import Vive.Core.Declarations.Names
import Vive.Core.Requirements.Graph
import Vive.Surface.Package.Signature

/-! Export commitments refer to admission facts. Locations, private locals,
    emitted symbols and optional optimizer summaries do not participate. -/
namespace Vive.Compiler.Package.Promises
open Lean
open Core (Result)

def slot (s : Core.Slot) : Json := Id.run do
  let mut row := Json.mkObj [("name",toJson s.name),("type",toJson s.ty)]
  if let some b := s.brand then row := row.setObjVal! "brand" (toJson b)
  if let some o := s.origins then
    let relation := match o with
      | .exact .. => "from" | .product .. => "both" | .alternatives .. => "any"
    row := row.setObjVal! relation (toJson o.roots)
  return row

def frame (d : Core.Proc) (logical : Option Json) : Json :=
  let row := Json.mkObj [("parameters",toJson d.params),("slots",toJson (d.args.map slot)),
    ("entry",toJson ((d.args.filter (·.live)).map (·.name))),("success",toJson d.yes),("refusal",toJson d.no)]
  let row := if d.capabilities.used then row.setObjVal! "protocol" (toJson d.capabilities) else row
  let row := if d.isMethod then row.setObjVal! "method" (toJson true) else row
  let row := if let some m := d.interfaceMember then row.setObjVal! "interface" (toJson m) else row
  let row := if !d.childWindows.isEmpty then row.setObjVal! "windows" (toJson d.childWindows) else row
  let row := if let some value := logical then row.setObjVal! "logical" value else row
  row

def requirement (u : Core.Requirements.Use) : Json :=
  let pred := match u.goal with
    | .binding call => bindingGoal call
    | goal => toJson goal
  guarded pred u.selectedBodies

def needs (m : Member) : List Json :=
  let bounds := (Core.Requirements.bounds (clientSignature m.signature)).map fun (k,n) =>
    toJson (Core.Requirements.Predicate.property k (.var n))
  let bounds := bounds ++ m.abi.withoutDestinations.map withoutDestinations ++
    (m.abi.conditionalReads?.getD []).map toJson
  let bounds := if m.signature.spawn? == some true then toJson "spawn" :: bounds else bounds
  m.requirements.foldl (fun acc u => requirement u :: acc) bounds

def guarantees (m : Member) : List String :=
  let props := [("withoutRefusal",m.withoutRefusal),("faultFree",!m.mayFault),
                ("workerSafe",m.workerSafe),("isolated",m.abi.isolated),("deadlockFree",m.signature.deadlockFree)]
  (props.filter Prod.snd).map Prod.fst

/-- Allocation sites are private. A public bound distinguishes any
    newly created resource from the exact paths of borrowed inputs. -/
def external : Core.Effects.Identity → Core.Effects.Identity
  | .fresh _ => .fresh []
  | id => id

def effects (m : Member) : Option Json :=
  if m.abi.isolated then some (.arr #[]) else
  m.abi.resourceFlow.map fun flow => unique (flow.effects.map fun e =>
    toJson {e with resource := external e.resource, mode := external e.mode})

def offer (m : Member) (logical : Option Json) : Json :=
  let row := Json.mkObj [("frame",frame (clientSignature m.signature) logical),("requires",unique (needs m)),
    ("ensures",toJson (guarantees m)),("readOnly",toJson m.abi.readOnly),("ownerReads",toJson m.abi.ownerReads),
    ("bankWrites",toJson m.abi.byteBankWrites),("trust",toJson m.abi.grants)]
  (effects m).elim row (row.setObjVal! "effects")

structure SlotType where
  spelling : String
  names : List String

/-- Both the written application and its dependencies matter to a caller. -/
def slotType? (keep : String → Bool) (s : String)
    (read : String → Option Core.Ty := fun t => (({} : Core.TypeScope).resolve [] t).toOption) : Option SlotType := do
  let ty ← read (Surface.Frame.unanchored s)
  let names := Core.Declarations.typeReferences [ty]
  guard (names.any keep)
  return ⟨ty.spell {},names⟩

def slotTypes (frame : Source.Signature) (read : String → Option SlotType := slotType? fun _ => true) :=
  frame.withTypes fun typeOf =>
    frame.formals.filterMap fun f => ((typeOf f).bind read).map (f.name,·)

/-- The implementation may rename its physical slots. Callers use the labels
    and permissions of the published declaration, even for an unwritten edit. -/
def sourceShape (frame : Source.Signature) (types : List (String × SlotType) := slotTypes frame) : Json :=
  let call := frame.logical.elim (Json.mkObj []) toJson
  let roles := frame.entry.filterMap fun
    | .slot f => some (f.name,f.mode)
    | .group marker => some (marker,.place)
    | .capability _ => none
  let call := call.setObjVal! "formals" (toJson roles)
  if types.isEmpty then call else
    call.setObjVal! "slotTypes" (Json.mkObj (types.map fun (k,t) => (k,toJson t.spelling)))

abbrev SlotTypes := Std.HashMap String (List (String × SlotType))

/-- Resolve each annotation once across the selected signatures. -/
def slotIndex (written : WrittenTypes) (frames : List Source.Declaration)
    (spell : String → String := id) : SlotTypes :=
  if written.relevant.isEmpty then {} else
  let procs := frames.filterMap (·.procedure)
  let raw := Std.HashSet.ofList (procs.flatMap fun p => p.frame.withTypes fun get => p.frame.formals.filterMap get)
  let types := Std.HashMap.ofList (raw.toList.filterMap fun s => do
    let t ← slotType? written.relevant.contains s written.read?
    return (s,{t with spelling := spell t.spelling}))
  if types.isEmpty then {} else .ofList (procs.filterMap fun p => do
    let slots := slotTypes p.frame fun s => types[s]?
    guard (!slots.isEmpty)
    return (Source.Targets.name p.name,slots))

/-- Include public slot aliases and their operands in the worker's type dependencies. -/
def operands (slots : SlotTypes) (workers : Std.HashSet String) : List String :=
  slots.toList.flatMap fun (name,types) => if workers.contains name then types.flatMap (·.2.names) else []

def shapes (frames : List Source.Declaration) (slots : SlotTypes) : Std.HashMap String Json :=
  .ofList (frames.filterMap fun d => d.procedure.map fun proc =>
    let key := Source.Targets.name proc.name
    (key,sourceShape proc.frame (slots.getD key [])))

/-- A reexport offers the defining worker's facts under the caller's spelling. -/
structure Published where
  name : String
  worker : Member
  shape : Option Json

structure BindingGroups where
  choices : Core.MethodLookup
  recursive : Thunk (String → List Core.ProcInstance)

/-- Direct obligations and transitions in the worker's own coordinates.
    An acyclic wrapper forwards the inner selected call in its requirements.
    Inside a recursive group the compact self-duty replaces those edges,
    so recover the actual substitutions from the checked calls. -/
private def bindingBody (workers : Std.HashMap String Member) (m : Member)
    (recursive : String → List Core.ProcInstance) (witness : Core.Requirements.Use) :
    List Core.Requirements.Use := Id.run do
  let self := Core.ProcInstance.mk m.signature.name (m.signature.params.map Core.Ty.var)
  let mut body := []
  for duty in m.requirements do
    let .binding app := duty.goal | continue
    if app == self && duty.selectedBodies.contains app then continue
    body := duty :: body
  -- Acyclic callers already carry the callee's actual obligations.
  for next in recursive self.name do
    if next == self then continue
    let some target := workers[next.name]? | continue
    -- A ground return to the entry needs no self-duty in the helper.
    -- Its own open method calls still constrain the incoming tuple.
    unless target.requirements.any (·.goal matches .binding _) do continue
    let link := {witness with goal := .binding next, selectedBodies := []}
    body := link :: body
  return body

/-- Dispatch can fix R to Plain while the caller still passes R.
    Carry both views independently across every selection. Missing
    positions must never alias each other or a caller variable. -/
private def arguments (route : Families.Arguments) (params : List String) :
    Core.TypeBindings.Env × Core.TypeBindings.Env × List Core.Ty := Id.run do
  let mut entry := []
  let mut actual := []
  let mut openArgs := []
  for name in params, arg in route.refined, field in route.entry, i in [:params.length] do
    let value ← match field with
      | some t => pure t
      | none =>
        let fresh := Core.Ty.var s!"#open{i}"
        openArgs := fresh :: openArgs
        pure fresh
    entry := (name,value) :: entry
    actual := (name,arg.getD value) :: actual
  return (entry,actual,openArgs)

private abbrev PendingBindings := List (String × Families.Arguments × Core.Requirements.Use)

private def defaultsApply (methods : Core.MethodLookup) (env : Core.TypeBindings.Env)
    (guards : List Core.ProcInstance) :=
  guards.all fun guard =>
    let call := guard.subst env
    (methods.target? call.name call.types).isNone

/-- The same exact selections discharge both the traversal and the
    published goal. A default overridden at entry cannot add duties. -/
private def activeBinding (methods : Core.MethodLookup) (env : Core.TypeBindings.Env)
    (use : Core.Requirements.Use) : Bool :=
  match use.goal with
  | .binding app =>
    let call := app.subst env
    defaultsApply methods env use.selectedBodies &&
      !(methods.choice call Core.ProcedureBindings.receiverTarget? matches .exact _)
  | _ => true

/-- A method left open in a helper may have a fixed receiver at its
    caller. Follow that selection even when no direct recursive call
    reaches its implementation. A variable receiver can still reach
    each matching registration; never infer a unique family argument
    by inventing a decomposition of an unknown type. -/
private def followBinding (methods : Core.MethodLookup) (entry : Core.TypeBindings.Env)
    (actual : Core.TypeBindings.Env) (openArgs : List Core.Ty) (equations : List (Core.Ty × Core.Ty))
    (images : Core.TypeBindings.Env) (pending : PendingBindings)
    (use : Core.Requirements.Use) : PendingBindings := Id.run do
  let .binding app := use.goal | return pending
  unless defaultsApply methods actual use.selectedBodies do return pending
  let call := app.subst actual
  let original := if entry == actual then call else app.subst entry
  -- A fresh variable belongs to this application only. Forget that
  -- position before entering another worker, not its fixed siblings.
  let retain := fun (args : List (Option Core.Ty)) =>
    if openArgs.isEmpty then args else
      args.map fun arg => arg.filter fun t => !Families.mentions openArgs t
  let enter := fun (rest : PendingBindings) name (route : Families.Arguments) =>
    let facts := route.equations.foldl (fun known pair =>
      if known.contains pair || (!openArgs.isEmpty &&
          (Families.mentions openArgs pair.1 || Families.mentions openArgs pair.2))
      then known else pair :: known) equations
    let next := {route with entry := retain route.entry, refined := retain route.refined, equations := facts}
    (name,next,use) :: rest
  let fromFamily := fun n f guards =>
    Families.arguments? methods n f call.types guards original.types openArgs images
  let fromReceiver := fun key target guards =>
    Families.receiver? methods key target call.types original.types openArgs guards images
  match methods.choice call Core.ProcedureBindings.receiverTarget? with
  | .exact _ => return pending
  | .original =>
    if !images.isEmpty && !openArgs.isEmpty && original.types.any (Families.mentions openArgs ·) then
      let some args := Families.direct? methods call original.types openArgs images | return pending
      return enter pending call.name args
    return enter pending call.name ⟨original.types.map some,call.types.map some,[],images⟩
  | .forward worker =>
    let key :: _ := call.types | return pending
    let some row := methods.lookup call.name | return pending
    let view ← if (row.receivers.lookup key).isSome then
        pure (fromReceiver key worker.name [])
      else do
        let .named n _ := key | return pending
        let some f := row.families.lookup n | return pending
        pure (fromFamily n f [])
    let some args := view | return pending
    return enter pending worker.name args
  | .missing =>
    let some row := methods.lookup call.name | return pending
    let guards := call :: use.selectedBodies.map (·.subst actual)
    let mut more := pending
    for (key,target) in row.receivers do
      let some args := fromReceiver key target guards | continue
      more := enter more target args
    for (name,family) in row.families do
      let some args := fromFamily name family guards | continue
      more := enter more family.target args
    return more

/-- Intersect facts in the duty's own coordinates. On one route A
    may be the array of a private field, on another A=C[2]. Neither
    C nor a particular private name is common, but U[2]=A still is. -/
private structure ActiveDuty where
  projected : Core.Requirements.Use
  route : Families.Arguments
  whole : List (Core.Ty × Core.Ty)

private def visitDuty (prior : Option ActiveDuty) (params : List String) (name : String)
    (route : Families.Arguments) (duty : Core.Requirements.Use) : ActiveDuty := Id.run do
  if let some row := prior then
    if row.whole.isEmpty then return {row with route := row.route.common route}
  let scope := bindingScope name params.length
  let projected := match prior with
    | some row => row.projected
    | none => duty.subst (params.zip scope.types)
  let roots := match projected.goal with
    | .binding app => (app :: projected.selectedBodies).flatMap (·.types)
    | _ => []
  let pairs := route.whole scope.types roots
  let some row := prior | return ⟨projected,route,pairs⟩
  return ⟨projected,row.route.common route,row.whole.filter pairs.contains⟩

/-- An entry substitution describes this duty, not every other call
    made by the same worker. Keep unrelated positions local even if
    dispatch learned their values from another associated equation. -/
private def bindingGuards (scope : Core.ProcInstance) (row : ActiveDuty) :
    List Core.ProcInstance := Id.run do
  let args := row.route.entry
  let alternatives := Families.alternatives row.route.equations args
  let .binding app := row.projected.goal | return [scope]
  let calls := app :: row.projected.selectedBodies
  let uses := fun t => calls.any fun call => call.types.any fun arg => arg.anyTerm (· == t)
  let mut guards := [scope]
  for (term,operand) in row.whole do
    guards := ⟨bindingEquality scope,[term,operand]⟩ :: guards
  for arg in args, localTy in scope.types, i in [:args.length] do
    let some t := arg | continue
    if uses localTy then
      for term in alternatives t do
        guards := {scope with types := scope.types.set i term} :: guards
  return guards

/-- A backedge can reach a different exact key just as an acyclic
    diamond can. Retain distinct substitutions until the worker's
    review limit. For larger orbits, continue with common facts, not
    a truncated list of visits that could omit a required binding. -/
private inductive Visits where
  | separate (seen : Std.HashSet Families.Arguments)
  | joined (facts : Families.Arguments)

private def Visits.enter (prior : Visits) (incoming : Families.Arguments) :
    Option (Visits × Families.Arguments) := do
  let (incoming,compact) := incoming.bounded
  match prior with
  | .separate seen =>
    if seen.contains incoming then none
    else if seen.size < 256 && (seen.isEmpty || compact) then
      return (.separate (seen.insert incoming),incoming)
    else
      let facts := seen.fold Families.Arguments.common incoming
      return (.joined facts,facts)
  | .joined prior =>
    let facts := prior.common incoming
    guard (facts != prior)
    return (.joined facts,facts)

/-- Only the active visits of each duty contribute to its public rule. -/
private def recursiveBindings (workers : Std.HashMap String Member)
    (groups : BindingGroups) (uses : List Core.Requirements.Use) :
    List Core.Requirements.Use := Id.run do
  let mut pending := uses.foldl (followBinding groups.choices [] [] [] [] []) []
  if pending.isEmpty then return []
  let mut bodies : Std.HashMap String (List Core.Requirements.Use × Visits) := {}
  let mut active : Std.HashMap (String × Nat) ActiveDuty := {}
  repeat
    let (name,incoming,witness) :: rest := pending | break
    pending := rest
    let some worker := workers[name]? | continue
    let (body,prior) := match bodies[name]? with
      | some row => row
      | none => (bindingBody workers worker groups.recursive.get witness,.separate {})
    let some (visits,route) := prior.enter incoming | continue
    bodies := bodies.insert name (body,visits)
    if body.isEmpty then continue
    let (entry,actual,openArgs) := arguments route worker.signature.params
    for duty in body, i in [:body.length] do
      unless activeBinding groups.choices actual duty do continue
      let key := (name,i)
      active := active.insert key (visitDuty active[key]? worker.signature.params name route duty)
      pending := followBinding groups.choices entry actual openArgs route.equations route.images pending duty
  let mut rows := []
  for (name,body,_) in bodies do
    let some worker := workers[name]? | continue
    let params := worker.signature.params
    let scope := bindingScope name params.length
    for i in [:body.length] do
      let some row := active[(name,i)]? | continue
      let guards := bindingGuards scope row
      rows := {row.projected with selectedBodies := guards ++ row.projected.selectedBodies} :: rows
  return rows

/-- Use the same receiver and family selections as admission, but keep
    worker names and operands instead of temporary instance aliases.
    Component membership and the published edge must use the same target. -/
def bindingGroups (members : List Member) (methods : Core.MethodTable) : BindingGroups :=
  let choices := (methods.index members.length).read
  ⟨choices,Core.deferredIndex fun _ =>
    let edges := members.map fun m =>
      let outgoing := match m.callTypes? with
        | none => m.calls.map fun n => Core.ProcInstance.mk n []
        | some types => (m.calls.zip types).map fun (n,ts) =>
          Core.AdmissionInstances.callTarget methods ⟨fun _ => none⟩ ⟨n,ts⟩
            (!m.signature.params.isEmpty) choices.choice
      (m.signature.name,outgoing)
    let recursive := Core.Requirements.recursiveEdges edges Prod.fst fun e => e.2.map (·.name)
    let index := Std.HashMap.ofList edges
    fun n => (index.getD n []).filter fun call => recursive n call.name⟩

/-- Pin the authored target even if a new declaration renumbers its worker. -/
def sourceRequirements (workers : Std.HashMap String Member)
    (children : Std.HashMap String (Core.Proc × Core.ExclusiveSlices.Prefix))
    (groups : BindingGroups) (uses : List Core.Requirements.Use) :=
  let extra := recursiveBindings workers groups uses
  let uses := uses.filter (activeBinding groups.choices [])
  let uses := if extra.isEmpty then uses else extra ++ uses
  if children.isEmpty then uses else
    let frame := fun n => (children[n]?).map Prod.snd
    let name := fun n => (children[n]?).elim n fun (d,_) => d.name
    uses.map fun u => (Core.ExclusiveSlices.frameUse frame u).rename name

/-- Index the defining workers once for both ordinary and receiver labels. -/
def publish (identity : String) (modules : List Surface.Package.Interface)
    (members : List Member) (frames : List Source.Declaration) (slices : List Core.SliceInterface)
    (slots : SlotTypes) (methods : Core.MethodTable) : List Published × (String → String → Option Published) :=
  let exposed := sliceMembers slices members ++ members
  let workers := Analysis.toMap exposed fun m => (m.signature.name,m)
  let headers := shapes frames slots
  let children := childFrames slices members
  let groups := bindingGroups exposed methods
  let find : String → String → Option Published := fun label symbol => do
    let m ← workers[symbol]?
    guard (!m.signature.isPrivate)
    return ⟨label,{m with requirements := sourceRequirements workers children groups m.requirements},headers[symbol]?⟩
  ((Surface.Package.exportedNames identity modules).filterMap fun e => find e.name e.symbol, find)

def add (wanted : String → Bool) (result : Json) (m : Published) : Result Json := do
  if !wanted m.name then return result
  if (result.getObjVal? m.name).isOk then throw s!"ambiguous public procedure {m.name}"
  return result.setObjVal! m.name (offer m.worker m.shape)

abbrev DeclarationRows := (String → Bool) → Result (List (String × String × Json))

def describe (publications : List Published) (names : Option (List String))
    (declarations : DeclarationRows := fun _ => .ok []) : Result Json := do
  let selected := names.map Std.HashSet.ofList
  let wanted := fun n => selected.all (·.contains n)
  let result ← publications.foldlM (add wanted) (Json.mkObj [])
  let result := (← declarations wanted).foldl (init := result) fun rows (name,field,shape) =>
    let row := (rows.getObjVal? name).toOption.getD (Json.mkObj [])
    rows.setObjVal! name (row.setObjVal! field shape)
  (names.getD []).forM fun name =>
    unless (result.getObjVal? name).isOk do throw s!"no public contract for {name}"
  return result

/-- Compare labels and numeric spellings directly. Structured obligations
    use their canonical JSON spelling as a set key. -/
inductive Item where
  | label (name : String)
  | number (text : String)
  | document (text : String)
  deriving Hashable, DecidableEq

def item : Json → Item
  | .str s => .label s
  | .num n => .number (toString n)
  | x => .document x.compress

def included (xs ys : Json) (message : String) : Result _root_.Unit := do
  let known := Std.HashSet.ofList ((← ys.getArr?).toList.map item)
  for value in ← xs.getArr? do
    unless known.contains (item value) do throw (message ++ value.compress)

def checkNeeds (old current : Json) (message : String) : Result _root_.Unit := do
  let prior := Need.partition (← old.getArr?)
  let next := Need.partition (← current.getArr?)
  included next.1 prior.1 message
  Need.check prior.2 next.2 message

def checkOwners (old current : Json) (message : String) : Result _root_.Unit := do
  let before : List Core.OwnerRead ← fromJson? old
  let after : List Core.OwnerRead ← fromJson? current
  before.forM fun grant => do
    unless grant.coveredBy after do throw (message ++ toString grant.position)

namespace Template

def dependencyMap (key : String) :=
  ["referencedTypes","referencedFrames"].contains key

/-- Pin the complete value of each saved dependency. -/
def dependencies (old current : Json) : Bool :=
  match old,current with
  | .obj a,.obj b =>
    let saved := fields a
    let names := Std.HashSet.ofList (saved.map Prod.fst)
    let kept := (fields b).filter fun r => names.contains r.1
    together (fun r _ s => r.1 == s.1 && same r.2 s.2) saved kept (List.Subset.refl _)
  | _,_ => same old current

/-- A partial pin keeps the public header and all named dependencies exact. -/
def keeps (old current : Json) : Bool :=
  match old,current with
  | .obj a,.obj b =>
    together (fun r _ s => r.1 == s.1 &&
      if dependencyMap r.1 then dependencies r.2 s.2 else same r.2 s.2)
      (fields a) (fields b) (List.Subset.refl _)
  | _,_ => false

def hasScope (j : Json) : Bool :=
  (j.getObjValAs? String "scope").toOption == some "definition"

def partial? (j : Json) : Option Json := do
  let .obj xs := j | none
  guard ((j.getObjValAs? Bool "partial").toOption == some true)
  return .obj (xs.erase compare "partial")

/-- Only a saved partial grant can omit individual dependency names. -/
def accepts (old current : Json) : Bool :=
  (partial? current).isNone &&
    match partial? old with
    | some saved => keeps saved current
    | none => same old current

end Template

def checkField (name key : String) (old current : Json) (entry : String := name) : Result _root_.Unit := do
  let field := name ++ "." ++ key
  match key with
  | "template" =>
    unless Template.hasScope old do
      throw s!"{field} has an incompatible approval scope. Compare 'vive package contract --entry {entry}' and renew it manually"
    unless Template.accepts old current do
      throw s!"{field} changed. Compare 'vive package contract --entry {entry}'"
  | "definition" | "providers" | "frame" | "type" | "table" | "codes" | "signature" | "referencedTypes" | "bindings" =>
    unless same current old do
      throw s!"{field} changed. Compare 'vive package contract --entry {entry}'"
  | "requires" => checkNeeds old current (field ++ " now needs ")
  | "ownerReads" => checkOwners old current (field ++ " no longer preserves input ")
  | "ensures" | "readOnly" => included old current (field ++ " no longer provides ")
  | _ => included current old (field ++ " now needs ")

def unknownField (name key : String) :=
  s!"{name}.{key} is unknown. Review 'vive package contract' before renewing this approval"

def checkFields (name : String) (compare : String → Json → Json → Result _root_.Unit)
    (promise facts : Json) : Result _root_.Unit := do
  (← Surface.Package.jsonPairs promise).forM fun (key,old) => do
    let .ok current := facts.getObjVal? key | throw (unknownField name key)
    compare key old current

/-- Receiver labels select ordinary worker promises without exporting separate names. -/
def checkEntry (name : String) (promise facts : Json) : Result _root_.Unit :=
  let methods := name ++ ".methods"
  let worker := fun label =>
    let member := methods ++ "." ++ label
    checkFields member fun k old cur => checkField member k old cur name
  checkFields name (fun k old cur =>
    if k == "methods" then checkFields methods worker old cur else checkField name k old cur) promise facts

/-- Declaration shapes are invariant. A replacement can require less and guarantee more. -/
def check (publications : List Published) (expected : Json)
    (declarations : DeclarationRows := fun _ => .ok []) : Result _root_.Unit := do
  let promises ← Surface.Package.jsonPairs expected
  let actual ← describe publications (some (promises.map Prod.fst)) declarations
  promises.forM fun (name,promise) => do
    checkEntry name promise (← actual.getObjVal? name)

end Vive.Compiler.Package.Promises
