import Vive.Core.SourceScope
import Vive.Core.Aliases
import Vive.Core.ExclusiveSlices.Lines
import Vive.Core.IR.ResidentCall
import Vive.Core.BufferRepeat
import Vive.Core.ValueInputs

/-! A synchronous split lends two disjoint mutable slices to a checked callee.
    The callee has no source name for the parked owner. Lower each child to its
    owner's slot and two scalar bounds. Only checked child operations can access
    the backing, and ordinary call return/refusal restores the single owner. -/
namespace Vive.Core.ExclusiveSlices

private def slot (name : String) (ty : Ty) : Slot := {name,ty,live := true}
private def loc (d : Proc) (words : List String) : Line := {location := d.location, content := .text words}

/-- Generated adapters already know the complete operand list and
    exits. Keep them separate even for formals named `with` or `else`. -/
def wrapperCall (d : Proc) (target : String) (args : List String) (edge : Check.Continuation) : Line :=
  {location := d.location, content := .invoke ⟨target,⟨some args,[]⟩,edge⟩, resolvedCall := some (d.params.map Ty.var)}

private def childWorker (name operation : String) (args locals : List Slot)
    (steps : Array (List String)) : Proc :=
  let site := s!"<mutslice.{operation}>"
  let frame := args.map (·.name)
  {name, params := ["T"], args, locals, yes := frame, no := frame,
   labels := [("refused",steps.size-1)], body := steps.map fun words => {location := site,content := .text words},
   location := site,origin := "<mutslice>",isPrivate := true,childWindows := [⟨1,2⟩]}

private def childArgs : List Slot :=
  [slot "root" (.buf (.var "T")), slot "first" .word, slot "count" .word]

private def exchange (name : String) : Proc :=
  childWorker name "exchange" (childArgs ++ [slot "i" .word, slot "item" (.var "T")])
    [{name := "pos", ty := .word}]
    #[["lt","i","count","else","refused"],["add","pos","first","i"],
      ["buffer.exchange","root","pos","item","else","refused"],["return","ok"],["return","err"]]

private def swap (name : String) : Proc :=
  childWorker name "swap" (childArgs ++ [slot "i" .word, slot "j" .word])
    [{name := "left", ty := .word}, {name := "right", ty := .word}]
    #[["lt","i","count","else","refused"],["lt","j","count","else","refused"],
      ["add","left","first","i"],["add","right","first","j"],
      ["buffer.swap","root","left","right","else","refused"],["return","ok"],["return","err"]]

private def names (stem : String) : Names :=
  ⟨stem++"root",stem++"first",stem++"count",stem++"cut",stem++"size",stem++"right",
   stem++"refused",stem++"exchange",stem++"swap"⟩

private partial def freshPrefix (procs : List Proc) (n := 0) : String :=
  let stem := s!"vive_exclusive_{n}_"
  let occurs := fun (w : String) => w.utf8ByteSize ≥ stem.utf8ByteSize && (w.splitOn stem).length > 1
  let used := procs.any fun d =>
    occurs d.name || d.slots.any (fun s => occurs s.name) || d.labels.any (fun label => occurs label.1) ||
      d.body.any (fun ln => ln.words.any occurs)
  if used then freshPrefix procs (n+1) else stem

/-- Lower a checked resident signature to its storage-specific transfers. -/
private def residentWorker (n : Names) (sourceName name : String) (d : Proc)
    (kind : EditOwner) (item : Slot) (extra : List Slot) : Proc × Option ResidentCall := Id.run do
  let owner := match kind with
    | .array count | .ownedArray count => [slot n.root (.array count item.ty)]
    | .buffer => [slot n.root (.buf item.ty)]
    | .view => [slot n.root (.view true item.ty)]
    | .slots => [slot n.root (.slots item.ty)]
    | .cell => [slot n.root (.cell item.ty)]
    | .child => [slot n.root (.buf item.ty), slot n.first .word, slot n.count .word]
  let fixed := owner ++ [slot n.cut .word]
  let args := fixed ++ extra
  let success := Std.HashSet.ofList d.yes
  let refused := Std.HashSet.ofList d.no
  let cur := n.root ++ "_cursor"
  let pos := n.root ++ "_position"
  let invoke := wrapperCall d sourceName (item.name :: extra.map (·.name)) (.branch "keep_yes" "keep_no")
  -- The original callback has no children and remains independently checked.
  -- Its exact first actual is the moved resident on both call continuations;
  -- discharge only that request here, never requests on ordinary extra inputs.
  let wrapperInputs := {d with requiredReadOnly := d.requiredReadOnly.filter (· != 0)}
  let requiredReadOnly := wrapperInputs.requiredReadOnlyFor args
  let worker : Proc := {d with
    name, args, requiredReadOnly, locals := [{item with live := false}],
    yes := fixed.map (·.name) ++ (extra.filter fun s => success.contains s.name).map (·.name),
    no := fixed.map (·.name) ++ (extra.filter fun s => refused.contains s.name).map (·.name), isPrivate := true,
    tabulate := none, byteMap := none, valueInputs := [], stagedResults := []}
  let resident : ResidentCall := {
    target := sourceName, root := 0, window := if kind == .child then some (1,2) else none, index := owner.length
    stateArgs := List.range' (owner.length+1) extra.length }
  -- Before dispatch, the editor owns every supplied input. Match the
  -- handler's refusal mask by disposing the same missing inputs once.
  let settle := (extra.reverse.filterMap fun s =>
    if s.live && !refused.contains s.name then some (loc d ["drop",s.name]) else none).toArray
  let fail := loc d ["return","err"]
  let early := settle.push fail
  let failed := if settle.isEmpty then #[] else #[fail]
  -- Before dispatch, a parked owner must be restored before disposing inputs.
  -- Share the handler's close exactly when both exits have the same custody.
  let restore (pc : Nat) (label : String) (close : String → Line) :=
    if settle.isEmpty then (label, [(n.refusal,pc)], early)
    else ("restore", [("restore",pc+1),(n.refusal,pc+2)], #[fail,close "restore"] ++ early)
  if let .ownedArray count := kind then
    -- Park the prefix and keep the final resident outside it. For an
    -- interior edit exchange that item with the selected one, returning
    -- each to its original position on both ordinary callback exits.
    let select := fun label => loc d ["prefix.exchange",cur,n.cut,item.name,"else",label]
    let put := fun label => loc d ["prefix.put",cur,item.name,"else",label]
    let close := fun label => loc d ["array.close",n.root,cur,"else",label]
    let (preflight,labels,tail) := restore 12 "close_no" close
    return ({worker with
      locals := {name := cur, ty := .arrayPrefix count item.ty} :: worker.locals,
      labels := [("invoke",4),("keep_yes",5),("put_yes",6),("close_yes",7),
                 ("keep_no",9),("put_no",10),("close_no",11)] ++ labels,
      body := #[loc d ["lt",n.cut,toString count,"else",n.refusal], loc d ["array.open",cur,n.root],
        loc d ["prefix.take",cur,item.name,"else",preflight], select "invoke", invoke,
        select "put_yes", put "put_yes", close "close_yes", loc d ["return","ok"],
        select "put_no", put "put_no", close "close_no"] ++ tail}, some resident)
  if kind == .view || (kind matches .array _) then
    -- The root and index stay parked while the callback edits the element.
    -- Byte-backed views validate the snapshot and preserve padding on write.
    -- An array exchanges the edited value back and forgets the displaced copy.
    let view := kind matches .view
    let loan := n.root ++ "_item"
    let get := if view then #[loc d ["view.read",item.name,n.root,n.cut,"else",n.refusal]]
      else #[loc d ["array.get",loan,n.root,n.cut,"else",n.refusal],
        loc d ["dup",item.name,loan], loc d ["drop",loan]]
    let write := if view then "view.write" else "array.exchange"
    let put := fun dest => loc d [write,n.root,n.cut,item.name,"else",dest]
    let discard := loc d [if view then "drop" else "clear",item.name]
    return ({worker with
      locals := if view then worker.locals else {name := loan, ty := .ref item.ty} :: worker.locals,
      labels := [("keep_yes",get.size+1),("keep_no",get.size+4),(n.refusal,get.size+6+failed.size)],
      body := get ++ #[invoke,
        put "keep_yes", discard, loc d ["return","ok"], put "keep_no", discard] ++ failed ++ early},
      if view then none else some resident)
  if kind == .cell then
    -- The singleton's allocation stays owned even while the handler owns its
    -- item. Putting the item back restores length one on either ordinary exit.
    let put := fun label => loc d ["buffer.put",cur,item.name,"else",label]
    let finish := fun label => loc d ["cell.from_buffer",n.root,cur,"else",label]
    let (preflight,labels,tail) := restore 9 "finish_no" finish
    return ({worker with
      locals := {name := cur, ty := .buf item.ty} :: worker.locals,
      labels := [("keep_yes",4),("finish_yes",5),("keep_no",7),("finish_no",8)] ++ labels,
      body := #[loc d ["lt",n.cut,"1","else",n.refusal], loc d ["buffer.from_cell",cur,n.root],
        loc d ["buffer.take",cur,item.name,"else",preflight], invoke,
        put "keep_yes", finish "finish_yes", loc d ["return","ok"],
        put "keep_no", finish "finish_no"] ++ tail},some resident)
  if kind == .slots then
    -- The callback cannot access the owner or index. After a successful
    -- take the same position is vacant, so both restoring puts succeed.
    let put := fun dest => loc d ["slots.put",n.root,n.cut,item.name,"else",dest]
    return ({worker with
      labels := [("keep_yes",2),("keep_no",4),(n.refusal,5+failed.size)],
      body := #[loc d ["slots.take",n.root,n.cut,item.name,"else",n.refusal], invoke,
        put "keep_yes", loc d ["return","ok"], put "keep_no"] ++ failed ++ early},some resident)
  -- A cursor parks a dense buffer while the handler owns its selected item.
  let (bounds,address) := if kind == .buffer then
    (#[loc d ["buffer.len",pos,n.root], loc d ["lt",n.cut,pos,"else",n.refusal]],n.cut)
    else (#[loc d ["lt",n.cut,n.count,"else",n.refusal], loc d ["add",pos,n.first,n.cut]],pos)
  return ({worker with
    locals := {name := pos, ty := .word} :: {name := cur, ty := .compact item.ty} :: worker.locals,
    childWindows := if kind == .child then [⟨1,2⟩] else [],
    labels := [("keep_yes",5),("close_yes",6),("keep_no",8),("close_no",9),("restore",11),(n.refusal,12)],
    body := bounds ++ #[loc d ["compact.open",cur,n.root,address,"else",n.refusal],
      loc d ["compact.next",cur,item.name,"else","restore"], invoke,
      loc d ["compact.keep",cur,item.name,"else","keep_yes"],
      loc d ["compact.close",n.root,cur,"else","close_yes"], loc d ["return","ok"],
      loc d ["compact.keep",cur,item.name,"else","keep_no"],
      loc d ["compact.close",n.root,cur,"else","close_no"], loc d ["return","err"],
      loc d ["compact.close",n.root,cur,"else","restore"]] ++ early}, some resident)

def editWorker (n : Names) (sourceName name : String) (d : Proc) (kind : EditOwner) : Result (Proc × Option ResidentCall) := do
  let item :: extra := d.args | throw "edit.call requires a resident parameter"
  unless d.nativeLeaf.isNone && !d.isMethod && (children d).isEmpty do
    throw "edit.call requires an ordinary checked resident procedure"
  let refusal := Std.HashSet.ofList d.no
  unless item.live && d.yes.contains item.name && refusal.contains item.name &&
      extra.all (fun a => a.live || !refusal.contains a.name) do
    throw "edit.call must retain the resident on both exits and add no outputs on refusal"
  return residentWorker n sourceName name d kind item extra

/-- Adapter discovery checks instructions in declaration order. All failures
    belong to the source operation requesting the adapter. -/
@[inline] def discover (ps : List Proc) (initial : α) (request : Proc → α → Line → Result α) : Result α := do
  let mut state := initial
  for d in ps do
    let visit := request d
    for line in d.body do
      state ← Check.atSource line.location (visit state line)
  return state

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

def editRequest (records : List Record) (scope : ProcedureScope) (n : Names) (stem : String)
    (d : Proc) (seen : Editors) (line : Line) : Result Editors := do
  let "edit.call" :: target :: parent :: _ := line.words | return seen
  let (sourceName, _) ← nameArg target
  let callee ← scope.resolveCall d.layoutSite sourceName
  let kind := editOwner records d parent
  let (ids,workers) := seen
  if ids.contains (callee.name,kind) then return seen
  let name := editName stem sourceName callee kind
  let worker ← editWorker n sourceName name callee kind
  return (ids.insert (callee.name,kind) name,worker :: workers)

/-- Build one adapter per selected resident edit and owner representation. -/
def editTargets (records : List Record) (scope : ProcedureScope) (n : Names) (stem : String)
    (procs : List Proc) : Result Editors :=
  discover procs ({},[]) (editRequest records scope n stem)

/-- The pair adapters requested for each lowered worker. -/
structure PairTargets where
  nestedSplits : List String := []
  ranges : List String := []

def pairRequest (scope : ProcedureScope) (d : Proc) (cs : List Slot)
    (targets : PairTargets) (line : Line) : Result PairTargets := do
  let command :: target :: parent :: _ := line.words | return targets
  let nested := command == "split.call" && cs.any (·.name == parent)
  unless nested || command == "ranges.call" do return targets
  let (name,_) ← nameArg target
  let callee ← scope.resolveCall d.layoutSite name
  if nested then
    if targets.nestedSplits.contains callee.name then return targets
    return {targets with nestedSplits := callee.name :: targets.nestedSplits}
  if targets.ranges.contains callee.name then return targets
  return {targets with ranges := callee.name :: targets.ranges}

def pairTargets (scope : ProcedureScope) (procs : List Proc) : Result PairTargets :=
  discover procs {} fun d => pairRequest scope d (children d)

def boundTargets (scope : ProcedureScope) (b : MethodBinding) : Result (List String) := do
  let generic ← scope.resolve b.origin b.method "procedure"
  if (children generic).isEmpty then return []
  return [generic.name, (← scope.resolve b.origin b.target).name]

-- Endpoints belong to the current parent. Only a successful bounds and separation
-- check can call the worker with the two new child windows, in the caller's order.
private def rangeWrappers (d template : Proc) (n : Names) (name : String) (root : Slot)
    (ordinary : List Slot) (outputs : List Slot → List String → List String) : List Proc := Id.run do
  let a := n.first++"_a"
  let b := n.first++"_b"
  let c := n.first++"_c"
  let e := n.first++"_e"
  let leftWidth := n.cut++"_width"
  let rightWidth := n.right++"_width"
  let endpoints := [a,b,c,e].map fun key => slot key .word
  let parent := [root,slot n.first .word,slot n.count .word] ++ endpoints
  let outer := root :: endpoints
  let pass := n.first++"_pass"
  let other := n.first++"_other"
  let invoke := fun target args => wrapperCall d target (args ++ ordinary.map (·.name)) (.otherwise n.refusal)
  let bounds := #[loc d ["le",a,b,"else",n.refusal], loc d ["le",c,e,"else",n.refusal],
    loc d ["le",b,n.count,"else",n.refusal], loc d ["le",e,n.count,"else",n.refusal],
    loc d ["le",b,c,"->",pass,other]]
  let separation := #[loc d ["le",e,a,"else",n.refusal]]
  let body := bounds ++ separation ++ #[loc d ["add",n.cut,n.first,a],loc d ["sub",leftWidth,b,a],
    loc d ["add",n.right,n.first,c],loc d ["sub",rightWidth,e,c],
    invoke name [n.root,n.cut,leftWidth,n.right,rightWidth],loc d ["return","ok"],loc d ["return","err"]]
  let inside := {template with
    name := name++"_ranges_child", args := parent++ordinary
    requiredReadOnly := template.requiredReadOnlyFor (parent++ordinary)
    locals := [n.cut,leftWidth,n.right,rightWidth].map fun key => {name := key, ty := .word}
    yes := outputs parent d.yes, no := outputs parent d.no, childWindows := [⟨1,2⟩]
    labels := [(other,bounds.size),(pass,bounds.size+separation.size),(n.refusal,body.size-1)], body}
  let direct := {template with
    name := name++"_ranges", args := outer++ordinary
    requiredReadOnly := template.requiredReadOnlyFor (outer++ordinary)
    locals := [{name := n.size, ty := .word}]
    yes := outputs outer d.yes, no := outputs outer d.no, labels := [(n.refusal,3)]
    body := #[loc d ["buffer.len",n.size,n.root],invoke inside.name [n.root,"0",n.size,a,b,c,e],
      loc d ["return","ok"],loc d ["return","err"]]}
  return [direct,inside]

/-- A source declaration emits its callable worker first, followed by
    any wrappers needed to adapt split or range arguments. -/
structure Group where
  worker : Proc
  wrappers : List Proc

def Group.members (g : Group) := g.worker :: g.wrappers

def Group.targets (sources : List Proc) (groups : List Group) :=
  Std.HashMap.ofList (sources.zipWith (fun d g => (d.name, (g.worker.origin, g.worker.name))) groups)

/-- Lower one source procedure and assemble its required pair adapters. -/
def lowerProc (records : List Record) (scope : ProcedureScope) (ids : List (String × String)) (edits : EditTargets) (n : Names)
    (pairs : PairTargets) (bound : List String) (d : Proc) :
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
  let root := slot n.root (.buf t)
  let head := root :: spans.flatMap fun c => [slot c.first .word, slot c.count .word]
  let outputs := fun (formals : List Slot) (xs : List String) =>
    formals.map (·.name) ++ xs.filter (fun name => !cs.any (·.name == name))
  let linked ← Check.atSource d.location (scope.resolve d.origin d.name)
  let some name := ids.lookup linked.name | throw (header "missing scoped callee")
  let worker := {d with
    name := name, isPrivate := true, args := head++ordinary
    requiredReadOnly := d.requiredReadOnlyFor (head++ordinary)
    yes := outputs head d.yes, no := outputs head d.no, body := ← rewrite spans}
  let worker ← (if d.isMethod || bound.contains linked.name then
    Check.atSource d.location (ValueInputs.addGenerated worker (spans.flatMap fun c => [c.first, c.count]))
    else pure worker)
  let body := (ValueInputs.bodyScope worker).slots
  let windows ← spans.mapM fun c => do
    let some first := body.findIdx? (·.name == c.first) | throw (header "missing child start")
    let some count := body.findIdx? (·.name == c.count) | throw (header "missing child count")
    pure (⟨first,count⟩ : ChildWindow)
  let worker := {worker with childWindows := windows}
  if cs.length == 1 then return ⟨worker, []⟩
  let splitHead := [root,slot n.cut .word]
  let invoke := fun args => wrapperCall d name (args ++ ordinary.map (·.name)) (.otherwise n.refusal)
  let call := invoke [n.root,"0",n.cut,n.cut,n.right]
  let wrapper := {d with
    name := name++"_split", isPrivate := true, isMethod := false, args := splitHead++ordinary
    requiredReadOnly := d.requiredReadOnlyFor (splitHead++ordinary)
    locals := [{name := n.size, ty := .word},{name := n.right, ty := .word}]
    yes := outputs splitHead d.yes, no := outputs splitHead d.no
    labels := [(n.refusal,5)], valueInputs := [], stagedResults := [], tabulate := none, byteMap := none
    body := #[loc d ["buffer.len",n.size,n.root],loc d ["le",n.cut,n.size,"else",n.refusal],
      loc d ["sub",n.right,n.size,n.cut],call,loc d ["return","ok"],loc d ["return","err"]]}
  let ranges := if pairs.ranges.contains linked.name then
    rangeWrappers d wrapper n name root ordinary outputs else []
  if !pairs.nestedSplits.contains linked.name then return ⟨worker, wrapper :: ranges⟩
  let rangeHead := [root,slot n.first .word,slot n.count .word,slot n.cut .word]
  let boundary := n.first++"_end"
  let reborrow := {wrapper with
    name := name++"_split_child", args := rangeHead++ordinary
    requiredReadOnly := wrapper.requiredReadOnlyFor (rangeHead++ordinary)
    childWindows := [⟨1,2⟩]
    locals := [{name := boundary, ty := .word},{name := n.right, ty := .word}]
    yes := outputs rangeHead d.yes, no := outputs rangeHead d.no
    body := #[loc d ["le",n.cut,n.count,"else",n.refusal],loc d ["add",boundary,n.first,n.cut],
      loc d ["sub",n.right,n.count,n.cut],invoke [n.root,n.first,n.cut,boundary,n.right],loc d ["return","ok"],loc d ["return","err"]]}
  return ⟨worker, wrapper :: reborrow :: ranges⟩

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

def Authored.interfaces (a : Authored) (scope : ProcedureScope) : List SliceInterface :=
  a.scope.procs.filterMap fun d => do
    guard (!d.isPrivate && !(children d).isEmpty)
    let (origin, base) ← a.targets[d.name]?
    let entries := ["","_split","_split_child","_ranges","_ranges_child"].filterMap fun suffix => do
      let entry ← scope.locals[(origin,base ++ suffix)]?
      return (suffix,entry.name)
    return ⟨{d with body := #[], labels := [], locals := []},entries⟩

/-- Resolve the checked body for an authored signature, including an exclusive child worker. -/
def Authored.target? (a : Authored) (finalScope : ProcedureScope) (name : String) : Option String := do
  let (origin, spelling) ← a.targets[name]?
  return (← (finalScope.resolve origin spelling).toOption).name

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

/-- Only freshly generated workers may link across their source modules. -/
def lower (p : Program) (headers : List Proc := []) (external : List SliceInterface := [])
    (packageName := "") (retain := false) : Result (Program × List Proc × Option Authored × List (Proc × ResidentCall)) := do
  let hasChild := p.procs.any fun d => d.args.any fun a => (element? a.ty).isSome
  let usesWorker := p.procs.any fun d => d.body.any fun line =>
    let op := line.words.headD ""
    op == "buffer.repeat" || op == "edit.call" || (!external.isEmpty && ["split.call","ranges.call"].contains op)
  unless hasChild || usesWorker do return (p,[],none,[])
  let locals ← ProcedureScope.bind p.procs
  let scope ← locals.addImports (headers ++ external.map (·.source))
  let stem := freshPrefix scope.procs
  let n := names stem
  let ids := locals.procs.zipIdx.filterMap fun (d,i) =>
    if (children d).isEmpty then none else some (d.name,stem++"callee_"++toString i)
  let imported := external.zipIdx.map fun (e,i) => (e,stem++"import_"++toString i)
  let ids := ids ++ imported.map fun (e,name) => (e.source.name,name)
  let aliases := imported.flatMap fun (e,name) => e.entries.map fun (suffix,target) => (name++suffix,target)
  let pairs ← pairTargets scope p.procs
  let publicPairs := if packageName.isEmpty then [] else
    (locals.procs.filter fun d => !d.isPrivate && (children d).length == 2).map (·.name)
  let pairs := {nestedSplits := publicPairs ++ pairs.nestedSplits, ranges := publicPairs ++ pairs.ranges : PairTargets}
  let (edits, editWorkers) ← editTargets p.records scope n stem p.procs
  let bound ← p.bindings.flatMapM fun b => Check.atSource b.location (boundTargets scope b)
  let emit := lowerProc p.records scope ids edits n pairs bound
  let groups ← p.procs.mapM emit
  let workers := (p.procs.zip groups).flatMap fun (source, group) =>
    if (children source).isEmpty then [] else group.members
  let usesSwap := p.procs.any fun d => d.body.any fun l => l.words.head? == some "slice.swap"
  let operations := exchange n.exchange :: ((if usesSwap then [swap n.swap] else []) ++ editWorkers.map Prod.fst)
  let operations := if packageName.isEmpty then operations else operations.map fun d =>
    if d.origin == "<mutslice>" then {d with origin := packageName ++ "/<mutslice>"} else d
  let operations := if p.procs.any (fun d => d.body.any (fun l => l.words.head? == some "buffer.repeat")) then
      BufferRepeat.worker (n.root ++ "_repeat") (packageName ++ "/<buffer.repeat>") :: operations
    else operations
  let targets := Group.targets locals.procs groups
  let replay := if retain then some (fun d => (emit d).map Group.members) else none
  let residents := editWorkers.filterMap fun (worker,edit) => edit.map (worker,·)
  return ({p with procs := operations ++ groups.flatMap Group.members}, operations ++ workers,
    some ⟨scope, targets, aliases, replay, if retain then edits else {}⟩, residents)

end Vive.Core.ExclusiveSlices
