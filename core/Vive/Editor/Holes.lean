-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Editor.Holes.Match

namespace Vive.Editor.Holes
open Core
open Compiler.Inspect (Effects)
open Lean (Json toJson)
open Identifier (short)

/-- Use the caller's checked import selections, including renamed workers. -/
private def scope (p : Edits.Program) (doc : Document) :
    Result (Surface.Frame.Callables × Surface.Frame.TypeNames) := do
  if let .file _ files := p.admission then
    let calls ← files.callScope doc.path
    return (calls,Surface.Driver.fileTypeNames files calls)
  let some idx := p.project?.bind (·.index? doc) | return ({},{})
  return (idx.calls,idx.typeNames)

private def bindings (p : Edits.Program) (doc : Document) :
    Result (Std.HashMap String Peer × Std.HashMap String Source.Declaration × Surface.Frame.TypeNames) := do
  let (calls,types) ← scope p doc
  let names := Source.preferredNames (calls.fileScope.elim {} (·.procedures))
  let visible := fun (name : String) (c : Surface.Frame.Callable) =>
    c.frame.member.elim name fun m =>
      let member := name.dropRight (m.name.length + 1) ++ "." ++ m.name
      if calls.memberTarget? member == some name then member else name
  let declarations := p.declarations
  let mut peers := {}
  let mut local_ := {}
  for q in p.checked.procs do
    let (file,line) := (sourceLine? q.decl.location).getD (q.decl.origin,0)
    let d? := declarations[(file,line,q.decl.sourceName)]?
    if let some d := d? then
      let physical := (p.docs[file]?.map (·.path)).getD file
      let name := short q.decl.sourceName
      let same := physical == doc.path
      if same then local_ := local_.insert q.decl.name d
      let peer := (calls.peerCalls[name]?.join).any fun grant =>
        grant.origin.number == line && (grant.modulePath == some physical || grant.modulePath == some file)
      -- An empty constructor is reachable by type.
      let empty := d.emptyValue?.isSome
      if same || empty || peer then
        let some proc := d.procedure | continue
        let (_,c) ← Surface.Frame.Callable.ofProcedure d.header proc
        peers := peers.insert q.decl.name ⟨visible name c,q,c,empty⟩
        continue
    -- A compiled provider supplies a signature without an editable declaration.
    let key := (d?.bind (·.procedure)).elim q.decl.name (fun proc => Source.Targets.name proc.name)
    let some spelling := names[key]? | continue
    let some c := calls.find? spelling | continue
    peers := peers.insert q.decl.name ⟨visible spelling c,q,c,false⟩
  return (peers,local_,types)

private def constraints (ctx : Context) (q : CheckedProc) :=
  (ctx.program.requirements.getD q.decl.name []).map (Declarations.requirement false)

/-- A fill edits the source once. Keep each expansion's bindings and
    effects, but only offer text proposed by every expansion. -/
private def sharedChoices (rows : Array Reply) : Array Reply := Id.run do
  if rows.size ≤ 1 then return rows
  let mut common := Std.HashSet.ofList (rows[0]!.options.map (·.text))
  for i in [1:rows.size] do
    let mut shared : Std.HashSet String := {}
    for option in rows[i]!.options do
      if common.contains option.text then shared := shared.insert option.text
    common := shared
  return rows.map fun row => {row with options := row.options.filter fun s => common.contains s.text}

/-- An open method can select different workers at existing call sites. -/
private def selectedCalls (e : Effects p) (applications : Thunk Applications)
    (q : Proc) (name : String) (types : List Ty) : List ProcInstance := Id.run do
  let site := ProcInstance.mk name types
  if types.isEmpty || p.methods.isEmpty then return [site]
  let target := e.targets[name]!
  unless target.decl.isMethod do return [site]
  if let some i := e.implementation? target types then return [i]
  return site :: (applications.get.getD q.name []).filterMap fun args =>
    e.implementation? target (TypeBindings.substTuple types (q.params.zip args))

/-- Trace open calls that might select an unfinished override on the
    first fill. Respect the bounds on the caller’s parameters. -/
private def unfinishedWorkers (ctx : Requirements.Context)
    (callers : Std.HashMap String (List Requirements.Call)) (unfinished : List String) : Result (Std.HashSet String) := do
  let mut routes : Std.HashMap String (List (String × Option (List Ty))) := {}
  for (name,b) in ctx.program.methods do
    if !b.targets.isEmpty && callers.contains name then
      for (ts,worker) in b.targets do routes := Analysis.prependRow routes (worker,name,some ts)
    unless b.hasDefault do
      let receivers := {b with targets := []}
      for worker in receivers.implementations do routes := Analysis.prependRow routes (worker,name,none)
  Analysis.Reachable.extendFromRoots unfinished (fun worker => do
    let mut prev := (callers.getD worker []).map (·.caller)
    for (name,exact) in routes.getD worker [] do
      if let some ts := exact then
        for c in callers.getD name [] do
          if canSelect ctx ctx.procs[c.caller]!.decl (c.bindings.map Prod.snd) ts then
            prev := c.caller :: prev
      else prev := name :: prev
    return prev) {}

/-- A suspended worker may become faulting or acquire a native effect.
    Recover the obligations that admission already discharged for its callers. -/
private def callerLimits (ctx : Requirements.Context) (applications : Thunk Applications)
    (affected : Std.HashSet String) : Result Limits := do
  let isolation ← ctx.isolation.get
  if isolation.blocked.isEmpty && isolation.nativeTypes.providers.isEmpty then return {}
  let p := ctx.program
  let methods := p.methodReader affected.size
  let selected : ProcInstance → Option ProcInstance := fun site => do
    guard (!(methods.lookup site.name).any (·.mayOverride site.types) || site.types.all TypeGrowth.isGround)
    let inst ← (methods.selectMethod site).toOption
    guard (affected.contains inst.name)
    return inst
  let mut roots : List (ProcInstance × Requirements.Predicate) := []
  for name in affected.toList do
    let q := ctx.procs[name]!
    let uses ← Parallel.requirements p q
    let held ← if ctx.faults.blocked.isEmpty || !q.decl.slots.any (·.ty.owns) then pure [] else
      q.filterMapReachable fun ins pc => do
        let .step (.call n ts args _) .. := ins | none
        let site : Requirements.Site := {pc,instruction := ins, transferred := none}
        let mandatory := (site.held q args).filter fun ty => ctx.disposal.val ty != some []
        some (mandatory.map (Requirements.Predicate.disposeOnFault ⟨n,ts⟩))
    let goals := uses.map (·.goal) ++ held.flatten
    if goals.isEmpty then continue
    let tuples := if q.decl.params.isEmpty then [] else applications.get.getD name []
    for args in [] :: tuples do
      let bindings := q.decl.params.zip args
      for raw in goals do
        let goal := raw.subst bindings
        let app ← match goal with
          | .workerSafe i | .isolated i => pure i
          | .restricted i _ =>
            if args.isEmpty && !q.decl.params.isEmpty && !i.types.isEmpty then continue
            else pure i
          | .disposeOnFault i ty => if (ctx.disposal.val ty).isNone then pure i else continue
          | _ => continue
        if let some inst := selected app then roots := (inst,goal) :: roots
  let reached ← Analysis.Reachable.reachableFromRoots roots fun (i,goal) => do
    let calls ← ctx.procs[i.name]!.calleesAt i.types
    return (calls.filterMap selected).map (·,goal)
  -- Inference uses isolation at the root and at recursive edges. A new
  -- effect can change precisely the workers that reach this selected body.
  let back := deferredIndex fun _ => do
    let links ← CallPolicy.instanceEdges p (reached.filterMap fun (i,goal) =>
      if goal matches .restricted .. then some i else none)
    return Dependents.predecessors links
  return reached.foldl (fun table (i,goal) =>
    let mask := if !(goal matches .restricted ..) then ctx.isolation else deferredIndex fun _ => do
      let changed := Analysis.Reachable.visit (← back.get) {} [i]
      -- The transfer index describes the unfinished graph. A trial can
      -- introduce dispatch or a provider anywhere on this caller path.
      let plain := deferredIndex fun _ => fun n => !affected.contains n && isolation.plainTransfer.get n
      return {isolation with selected := changed.fold (fun t j => t.insert j true) isolation.selected,
                             plainTransfer := plain}
    let limit := CallerLimit.mk goal (ctx.procs[i.name]!.decl.params.zip i.types) mask
    Analysis.prependRow table (i.name,limit)) {}

private def report (input : Edits.Program) (doc : Document) (holes : Array Hole)
    (cursor? : Option Hole) : Result (Array Reply) := do
  let p := input.checked
  let (peers,decls,types) ← bindings input doc
  let marks := Analysis.toMapArray holes fun h => (h.marker,h)
  let effects ← Effects.ofChecked p
  let requirements := {Requirements.Context.ofProgram p effects.faults (some effects.workers) with
    isolation := Thunk.pure (.ok effects.isolation)}
  let applications : Thunk Applications := deferredIndex fun _ =>
    let instances := if effects.faults.instances.isEmpty then (p.methodInstances true).toOption.getD []
      else effects.faults.instances.map Prod.fst
    instances.foldl (fun table i => if i.types.isEmpty then table else
      Analysis.prependRow table (i.name,i.types)) {}
  let mut points := #[]
  let mut calls := []
  let mut unfinished := []
  for q in p.procs do
    for (n,types) in ← q.callSites do
      for site in selectedCalls effects applications q.decl n types do
        let binds := if site.types.isEmpty then [] else requirements.procs[site.name]!.decl.params.zip site.types
        calls := (site.name,Requirements.Call.mk q.decl.name q.decl.location binds) :: calls
    let some decl := decls[q.decl.name]? | continue
    let mut sites := #[]
    for (name,pc) in q.decl.labels do
      if let some h := marks[name]? then sites := sites.push (pc,h)
    if sites.isEmpty then continue
    -- All unfinished procedures and their callers are ineligible, even
    -- when the editor asks for completions at a single marker.
    unfinished := q.decl.name :: unfinished
    if let some cursor := cursor? then
      sites := sites.filter (fun (_,h) => h.marker == cursor.marker)
      if sites.isEmpty then continue
    points := points.push (q,decl,sites.toList)
  let callers := Requirements.indexCalls calls
  let dependent ← unfinishedWorkers requirements callers unfinished
  let pending : Thunk Applications := deferredIndex fun _ =>
    p.methods.foldl (fun table (name,b) =>
      let ts := b.targets.filterMap fun (args,n) => if dependent.contains n then some args else none
      if ts.isEmpty then table else table.insert name ts) {}
  let eligible := peers.toList.filterMap fun (name,target) =>
    if target.worker.decl.capabilities.used then none
    else if dependent.contains name && (requirements.method? name).isNone then none
    else some target
  let limits := deferredIndex fun _ => callerLimits requirements applications dependent
  let ctx : Context := ⟨input,effects,requirements,callers,limits,
    p.declarations,applications,dependent,pending,eligible.mergeSort (·.spelling < ·.spelling),
    Std.HashSet.ofList (doc.rows.flatten.toList.map Surface.Frame.symbolText),types⟩
  let mut reports : Std.HashMap String (Array Reply) := {}
  for (q,decl,sites) in points do
    let states ← Compiler.Inspect.sites p q effects (sites.map Prod.fst)
    let procedure := Thunk.mk fun _ =>
      [("entry",toJson q.decl.sourceName),("grants",toJson (Compiler.Inspect.grantReport q)),
       ("requirements",toJson (constraints ctx q))]
    for ((_,hole),snapshot) in sites.zip states do
      let reply ← frameReply ctx q decl hole snapshot
      let fields := Thunk.mk fun _ =>
        let state := (snapshot.stateFields p.records).map fun (key,value) => (key,toJson value)
        [("name",toJson hole.name),("range",toJson hole.range)] ++ procedure.get ++ state ++ reply.fields.get
      let reply := {reply with fields}
      reports := reports.alter hole.name fun old => some ((old.getD #[]).push reply)
  let mut rows := #[]
  let requested := if let some h := cursor? then #[h] else holes
  for h in requested do
    let some rs := reports[h.name]? | throw s!"{h.name}: no checked operation for this hole"
    rows := rows ++ sharedChoices rs
  return rows

structure Sources where
  texts : Std.HashMap String String := {}
  project : Option Project := none
  library? : Option System.FilePath := none

/-- Both the CLI and completion use the same admitted overlay. -/
private def checkDraft (doc : Document) (sources : Sources)
    (draft : Draft) (cursor? : Option Hole := none) : IO (Array Reply) := do
  let texts := sources.texts.insert doc.path draft.source
  let input ← if let some project := sources.project then
    Edits.ofProject (← project.refresh texts (some doc.path))
  else do
    let providers ← Surface.ModuleGraph.providerPaths sources.library?.toList texts
    Edits.ofFile doc.path texts.toList providers
  let some key := input.documentKey? doc.path
    | throw (IO.userError "file is outside the selected program")
  if draft.remaining.isEmpty then return #[]
  let program ← input.program
  IO.ofExcept (report program program.docs[key]! draft.remaining cursor?)

def query (doc : Document) (sources : Sources)
    (fills : List (String × String)) : IO Json := do
  let holes ← IO.ofExcept (discover doc)
  let draft ← IO.ofExcept (overlay doc holes fills)
  let rows ← checkDraft doc sources draft
  let complete := draft.remaining.isEmpty
  return Json.mkObj [("status",toJson (if complete then "complete" else "incomplete")),
    ("admitted",toJson complete),("holes",toJson rows),("edits",toJson draft.edits)]

def completion (doc : Document) (sources : Sources)
    (holes : Array Hole) (h : Hole) : IO Json := do
  let draft ← IO.ofExcept (overlay doc holes [])
  let rows ← checkDraft doc sources draft (some h)
  let marker := doc.map.source.extract (Document.offset doc.map h.range.start) (Document.offset doc.map h.range.end)
  let options := rows[0]!.options.toArray
  let width := (toString options.size).length
  return .arr <| options.mapIdx fun i suggestion =>
    let rank := String.mk ((toString i).toList.leftpad width '0')
    let edit : Lean.Lsp.TextEdit := {range := h.range,newText := suggestion.text}
    Json.mkObj [("label",toJson suggestion.text),("filterText",toJson marker),
      ("sortText",toJson rank),("textEdit",toJson edit)]

private structure Options where
  project : Array String := #[]
  library? : Option System.FilePath := none
  fills : List (String × String) := []

private def options (opts : Options) : List String → Option Options
  | [] => if opts.library?.isNone || opts.project.isEmpty then some opts else none
  | "--fill" :: name :: text :: rest => options {opts with fills := (name,text) :: opts.fills} rest
  | "--project" :: path :: rest => options {opts with project := #[path] ++ opts.project} rest
  | "--core-library" :: path :: rest => options {opts with library? := some path} rest
  | "--feature" :: name :: rest => options {opts with project := opts.project ++ #["--feature",name]} rest
  | _ => none

def command (args : List String) : IO UInt32 := do
  let usage := "vive holes FILE [--core-library FILE | --project DIR [--feature NAME]...] [--fill NAME EXPRESSION]..."
  let file :: flags := args | IO.eprintln usage; return 2
  let some opts := options {} flags | IO.eprintln usage; return 2
  try
    let path ← IO.FS.realPath file
    let doc := Document.parse path.toString (← IO.FS.readFile path)
    let project ← if opts.project.isEmpty then pure none else some <$> Project.load opts.project
    IO.println (← query doc {project,library? := opts.library?} opts.fills).compress
    return 0
  catch e =>
    IO.eprintln (Json.mkObj [("status","rejected"),("admitted",false),("reason",toJson e.toString)]).compress
    return 2

end Vive.Editor.Holes
