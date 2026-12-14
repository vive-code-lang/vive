import Vive.Core.SourceScope
import Vive.Source.Targets
import Vive.Core.TypeSyntax
import Vive.Core.ExclusiveSlices.Resident
import Vive.Core.ExclusiveSlices.ChildFrame
import Vive.Core.BufferRepeat
import Vive.Core.ValueInputs

/-! A synchronous split lends two disjoint mutable slices to a checked callee.
    The callee has no source name for the parked owner. Lower each child to its
    owner's slot and two scalar bounds. Only checked child operations can access
    the backing, and ordinary call return/refusal restores the single owner. -/
namespace Vive.Core.ExclusiveSlices

private def childWorker (origin name operation : String) (args locals : List Slot)
    (steps : Array (List String)) : Proc :=
  let site := s!"<mutslice.{operation}>"
  let frame := args.map (·.name)
  {name, params := ["T"], args, locals, yes := frame, no := frame,
   labels := [("refused",steps.size-1)], body := steps.map fun words => {location := site,content := .text words},
   location := site,origin,isPrivate := true,childWindows := [⟨1,2⟩]}

private def childArgs : List Slot :=
  [liveSlot "root" (.buf (.var "T")), liveSlot "first" .word, liveSlot "count" .word]

private def exchange (origin name : String) : Proc :=
  childWorker origin name "exchange" (childArgs ++ [liveSlot "i" .word, liveSlot "item" (.var "T")])
    [{name := "pos", ty := .word}]
    #[["lt","i","count","else","refused"],["add","pos","first","i"],
      ["buffer.exchange","root","pos","item","else","refused"],["return","ok"],["return","err"]]

private def swap (origin name : String) : Proc :=
  childWorker origin name "swap" (childArgs ++ [liveSlot "i" .word, liveSlot "j" .word])
    [{name := "left", ty := .word}, {name := "right", ty := .word}]
    #[["lt","i","count","else","refused"],["lt","j","count","else","refused"],
      ["add","left","first","i"],["add","right","first","j"],
      ["buffer.swap","root","left","right","else","refused"],["return","ok"],["return","err"]]

private def names (stem : String) : Names :=
  ⟨stem++"root",stem++"first",stem++"count",stem++"cut",stem++"size",stem++"right",
   stem++"refused",stem++"exchange",stem++"swap"⟩

/-- Reserve every generated namespace embedded in a source spelling.
    Source and imported helpers can occupy several consecutive prefixes. -/
private def freshPrefix (procs : List Proc) : String := Id.run do
  let base := "vive_exclusive_"
  let reserve := fun (used : Std.HashSet String) (word : String) =>
    if word.utf8ByteSize < base.utf8ByteSize + 2 then used else reserveName base word used
  let mut used := {}
  for d in procs do
    used := reserve used d.name
    for slot in d.slots do used := reserve used slot.name
    for (label,_) in d.labels do used := reserve used label
    for row in d.body do
      for word in row.words do used := reserve used word
  -- The first gap among distinct spellings is at most the size of the set.
  for i in [:used.size] do
    let name := toString i
    if !used.contains name then return base ++ name ++ "_"
  return base ++ toString used.size ++ "_"
where
  reserveName (base word : String) (used : Std.HashSet String) : Std.HashSet String :=
    let spelling := word.dropWhile (· != base.get 0)
    (spelling.splitOn base).tail.foldl (init := used) fun seen suffix =>
      let stop := suffix.posOf '_'
      if stop == suffix.endPos then seen else seen.insert (suffix.extract 0 stop)

/-- Collect the operands and sites that request an adapter. Resolve
    only those requests, in source order within each declaration. -/
@[inline] def discover (ps : List Proc) (initial : α) (select : Proc → Line → Option β)
    (request : Proc → Line → α → β → Result α) : Result α :=
  ps.foldlM (init := initial) fun state d =>
    let pick := select d
    let selected := d.body.filterMap fun line => (pick line).map (line,·)
    selected.foldlM (init := state) fun seen (line,key) => Check.atSource line.location (request d line seen key)

abbrev Editors := EditTargets × List (Proc × Option ResidentCall)

/-- Identify an adapter by the handler and the collection it edits.
    Module-local names may repeat. Their source origin stays fixed even
    when linking assigns a different ordinal to the handler. -/
def editName (stem spelling : String) (callee : Proc) (kind : EditOwner) : String :=
  let store := match kind with
    | .array count => s!"array{count}"
    | .ownedArray count => s!"ownedArray{count}"
    | .buffer => "buffer"
    | .view => "view"
    | .slots => "slots"
    | .cell => "cell"
    | .child => "child"
  let key := if callee.isPrivate then [callee.origin, spelling] else [spelling]
  stem ++ "edit_" ++ store ++ "_" ++ Vive.Identifier.sequence key

@[inline] def editOperands? (line : Line) : Option (String × String) :=
  match line.content with
  | .text ("edit.call" :: target :: parent :: _) => some (target,parent)
  | _ => none

def editRequest (records : List Record) (scope : ProcedureScope) (n : Names) (stem : String)
    (d : Proc) (line : Line) (seen : Editors) (key : String × String) : Result Editors := do
  let (target,parent) := key
  let (sourceName, _) ← nameArg target
  let callee ← scope.resolveAt d.layoutSite line.issuedIn sourceName
  let kind := editOwner records d parent
  let (ids,workers) := seen
  if ids.contains (callee.name,kind) then return seen
  let name := editName stem sourceName callee kind
  let worker ← editWorker n sourceName name callee kind
  return (ids.insert (callee.name,kind) name,worker :: workers)

/-- Build one adapter per selected resident edit and owner representation. -/
def editTargets (records : List Record) (scope : ProcedureScope) (n : Names) (stem : String)
    (procs : List Proc) : Result Editors :=
  discover procs ({},[]) (fun _ => editOperands?) (editRequest records scope n stem)

/-- The pair adapters requested for each lowered worker. -/
abbrev PairTargets := Std.HashSet (String × PairForm)

@[inline] def pairOperands? (children : List Slot) (line : Line) : Option (PairForm × String) := do
  let .text (op :: target :: parent :: _) := line.content | none
  let kind ← match op with
    | "split.call" => some PairKind.split
    | "ranges.call" => some .ranges
    | "#window" => some .window
    | _ => none
  return (if children.any (·.name == parent) then .child kind else .owner kind, target)

/-- A grant must be able to form the handler's refusal frame before entry. -/
def freshRefusal? (d : Proc) := d.args.find? fun slot => !slot.live && d.liveOnExit false slot

def missingOutput (s : Slot) :=
  s!"a child grant can refuse before creating '{s.name}'. Forward existing children directly"

def pairRequest (scope : ProcedureScope) (d : Proc) (line : Line) (targets : PairTargets) (key : PairForm × String) :
    Result PairTargets := do
  let (form,target) := key
  let (name,_) ← nameArg target
  let callee ← scope.resolveAt d.layoutSite line.issuedIn name
  if let some slot := freshRefusal? callee then throw (missingOutput slot)
  let seen := targets.insert (callee.name,form)
  -- A whole-buffer range pair calls the nested adapter at origin zero.
  return if form matches .owner .ranges then seen.insert (callee.name,.child .ranges) else seen

def pairTargets (scope : ProcedureScope) (procs : List Proc) : Result PairTargets :=
  discover procs {} (fun d => pairOperands? (children d)) (pairRequest scope)

def boundTargets (scope : ProcedureScope) (b : MethodBinding) : Result (List String) := do
  let generic ← scope.resolveBinding b.origin b.method b.methodIssuer?
  if (children generic).isEmpty then return []
  return [generic.name, (← scope.resolveBinding b.origin b.target b.targetIssuer?).name]

private def pairForms : Nat → List PairForm
  | 1 => [.owner .window,.child .window]
  | 2 => [.owner .split,.child .split,.owner .ranges,.child .ranges]
  | _ => []

/-- Export every callable grant for public handlers and templates. -/
def PairTargets.includeAll (pairs : PairTargets) (exported : List Proc) : PairTargets :=
  exported.foldl (init := pairs) fun seen d =>
    let forms := pairForms (children d).length
    if forms.isEmpty || (freshRefusal? d).isSome then seen
    else forms.foldl (fun added form => added.insert (d.name,form)) seen

/-- A source declaration emits its callable worker first, followed by
    any wrappers needed to adapt split or range arguments. -/
structure Group where
  worker : Proc
  wrappers : List Proc

def Group.members (g : Group) := g.worker :: g.wrappers

def Group.targets (sources : List Proc) (groups : List Group) :=
  Std.HashMap.ofList (sources.zipWith (fun d g => (d.name, (g.worker.origin, g.worker.name))) groups)

/-- Lower one source procedure and assemble its required pair adapters. -/
def lowerProc (records : List Record) (scope : ProcedureScope) (ids : ChildTargets) (edits : EditTargets) (n : Names)
    (pairs : PairTargets) (bound : Std.HashSet String) (d : Proc) :
    Result Group := do
  let header := fun reason : String => s!"{d.location}: {reason}"
  let cs := children d
  let ordinary := d.args.drop cs.length
  if ordinary.any (fun s => (element? s.ty).isSome) || d.locals.any (fun s => (element? s.ty).isSome) then
    throw (header "exclusive children must be leading borrowed parameters")
  for c in cs do
    unless c.live && d.yes.contains c.name && d.no.contains c.name && c.origins.isNone do
      throw (header s!"exclusive child '{c.name}' must stay in its parameter on both exits")
  let rewrite := fun spans => d.body.mapM fun l => (lowerLine records scope ids edits n d spans l).mapError fun e => s!"{l.location}: {e}"
  if cs.isEmpty then return ⟨{d with body := ← rewrite []}, []⟩
  if d.nativeLeaf.isSome then throw (header "an exclusive child requires a checked callee")
  let some t := element? cs.head!.ty | throw (header "expected an exclusive child")
  let spans : List Child ← (match cs with
    | [child] => pure [⟨child.name,n.first,n.count,t⟩]
    | [left,right] => do
      unless element? right.ty == some t do throw (header "the children of one split must have the same element type")
      pure [⟨left.name,n.first,n.count,t⟩,⟨right.name,n.cut,n.right,t⟩]
    | _ => throw (header "a scoped callee takes one child or one pair of children"))
  let linked ← Check.atSource d.location (scope.resolve d.origin d.name)
  let some name := ids[linked.name]? | throw (header "missing scoped callee")
  let frame : ChildFrame := ⟨name,t,spans⟩
  let worker := frame.worker d n (← rewrite spans)
  let worker ← (if d.isMethod || bound.contains linked.name then
    Check.atSource d.location (ValueInputs.addGenerated worker (spans.flatMap fun c => [c.first, c.count]))
    else pure worker)
  let body := (ValueInputs.bodyScope worker).slots
  let windows ← spans.mapM fun c => do
    let some first := body.findIdx? (·.name == c.first) | throw (header "missing child start")
    let some count := body.findIdx? (·.name == c.count) | throw (header "missing child count")
    pure (⟨first,count⟩ : ChildWindow)
  let worker := {worker with childWindows := windows}
  let forms := (pairForms cs.length).filter fun form => pairs.contains (linked.name,form)
  return ⟨worker, forms.map fun k => (frame.wrapper d n k).install d⟩

/-- Policy bindings are checked against authored signatures. Only afterwards do
    their targets acquire the final name of an ordinary procedure or child worker. -/
structure Authored where
  scope : ProcedureScope
  targets : Std.HashMap String (String × String)
  importedNames : List (String × String) := []
  /-- The proof reader uses the same naming environment for independently
      observed commands and their labels. Ordinary admission discards it. -/
  replay? : Option (Proc → Result (List Proc)) := none
  /-- Associate each retained resident request with its emitted adapter. -/
  edits : EditTargets := {}

private def linkable (templates : Std.HashSet String) (d : Proc) :=
  !d.isPrivate || templates.contains d.origin

def Authored.interfaces (a : Authored) (scope : ProcedureScope)
    (templates : Std.HashSet String) : List SliceInterface :=
  a.scope.procs.filterMap fun d => do
    guard (linkable templates d && !(children d).isEmpty)
    let (origin, base) ← a.targets[d.name]?
    let forms := pairForms (children d).length
    let entries := ("" :: forms.map PairForm.suffix).filterMap fun suffix => do
      let entry ← scope.locals[(origin,base ++ suffix)]?
      return (suffix,entry.name)
    -- Templates can select a private authored signature from another package.
    let name := if d.isPrivate then d.name.takeWhile (· != '@') ++ "@" ++ d.origin else d.name
    return ⟨{d with name,body := #[], labels := [], locals := []},entries⟩

/-- Resolve the checked body for an authored signature, including an exclusive child worker. -/
def Authored.target? (a : Authored) (finalScope : ProcedureScope) (name : String) : Option String := do
  let (origin, spelling) ← a.targets[name]?
  return (← (finalScope.resolve origin spelling).toOption).name

/-- Publish fresh private workers and aliases for checked import headers.
    The lexical source scope remains unchanged. -/
def callScope (scope : ProcedureScope) (headers workers : List Proc) (authored : Option Authored) : ProcedureScope :=
  let publicWorkers := workers.foldl (fun m (d : Proc) => m.insert d.name (scope.locals.getD (d.origin,d.name) d)) scope.publics
  let imported := procIndex headers
  let publics := ((authored.map (·.importedNames)).getD []).foldl (init := publicWorkers) fun m (alias,target) =>
    (imported.get.val target).elim m (m.insert alias)
  {scope with publics}

def Authored.linkMethods (authored : Authored) (finalScope : ProcedureScope)
    (methods : MethodTable) : Result MethodTable := do
  let linked := fun name => match authored.target? finalScope name with
    | some id => pure id
    | none => if finalScope.procs.any (·.name == name) then pure name else throw s!"missing authored method target '{name}'"
  methods.mapM fun (name, bindings) => do
    let targets ← bindings.targets.mapM fun (types, target) => do return (types, ← linked target)
    let receivers ← bindings.receivers.mapM fun (ty, target) => do return (ty, ← linked target)
    let families ← bindings.families.mapM fun (n,f) => do return (n,{f with target := ← linked f.target})
    return (← linked name, {bindings with targets, receivers, families})

/-- Adapter requests are literal operations. Ordinary structured calls
    keep their operands and exits separate throughout discovery. -/
@[inline] private def requests (select : String → Bool) (d : Proc) : Bool :=
  d.body.any fun line =>
    match line.content with
    | .text (op :: _) => select op
    | _ => false

/-- An adapter can use imported children without introducing a local window. -/
def needsWorker (imported : Bool) (d : Proc) :=
  d.args.any (fun a => (element? a.ty).isSome) || requests (fun op =>
    op == "buffer.repeat" || op == "edit.call" || (imported && Source.Targets.storageHandler op)) d

/-- Only freshly generated workers may link across their source modules. -/
def lower (p : Program) (headers : List Proc := []) (external : List SliceInterface := [])
    (packageName := "") (retain := false) (templates : Std.HashSet String := {}) :
    Result (Program × List Proc × Option Authored × List (Proc × ResidentCall)) := do
  unless p.procs.any (needsWorker !external.isEmpty) do return (p,[],none,[])
  let locals ← ProcedureScope.bind p.procs
  let scope ← locals.addImports (headers ++ external.map (·.source))
  let stem := freshPrefix scope.procs
  let n := names stem
  let ids := locals.procs.zipIdx.filterMap fun (d,i) =>
    if (children d).isEmpty then none else some (d.name,stem++"callee_"++toString i)
  let imported := external.zipIdx.map fun (e,i) => (e,stem++"import_"++toString i)
  let ids := Std.HashMap.ofList (ids ++ imported.map fun (e,name) => (e.source.name,name))
  let aliases := imported.flatMap fun (e,name) => e.entries.map fun (suffix,target) => (name++suffix,target)
  let pairs ← pairTargets scope p.procs
  let exported := if packageName.isEmpty then [] else locals.procs.filter (linkable templates)
  let pairs := pairs.includeAll exported
  let (edits, editWorkers) ← editTargets p.records scope n stem p.procs
  let bound ← p.bindings.flatMapM fun b => Check.atSource b.location (boundTargets scope b)
  let emit := lowerProc p.records scope ids edits n pairs (Std.HashSet.ofList bound)
  let groups ← p.procs.mapM emit
  let workers := (p.procs.zip groups).flatMap fun (source, group) =>
    if (children source).isEmpty then [] else group.members
  let origin := if packageName.isEmpty then "<mutslice>" else packageName ++ "/<mutslice>"
  let operations := editWorkers.map Prod.fst
  let operations := if p.procs.any (requests (· == "slice.swap")) then swap origin n.swap :: operations else operations
  let operations := if p.procs.any (requests (· == "slice.exchange")) then exchange origin n.exchange :: operations else operations
  let operations := if p.procs.any (requests (· == "buffer.repeat")) then
      BufferRepeat.worker (n.root ++ "_repeat") (packageName ++ "/<buffer.repeat>") :: operations
    else operations
  let targets := Group.targets locals.procs groups
  let replay := if retain then some (fun d => (emit d).map Group.members) else none
  let residents := editWorkers.filterMap fun (worker,edit) => edit.map (worker,·)
  return ({p with procs := operations ++ groups.flatMap Group.members}, operations ++ workers,
    some ⟨scope, targets, aliases, replay, if retain then edits else {}⟩, residents)

end Vive.Core.ExclusiveSlices
