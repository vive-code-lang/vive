import Vive.Values.SourceScope
import Vive.Values.Aliases
import Vive.Values.IR.ResidentCall
import Vive.Values.ValueInputs

/-! A synchronous split lends two disjoint mutable slices to a checked callee.
    The callee has no source name for the parked owner. Lower each child to its
    owner's slot and two scalar bounds. Only checked child operations can access
    the backing, and ordinary call return/refusal restores the single owner. -/
namespace Vive.Values.ExclusiveSlices

private def element? : Ty → Option Ty
  | .named "mutslice" [t] => some t
  | _ => none

private def children (d : Proc) := d.args.takeWhile fun s => (element? s.ty).isSome

private structure Child where
  name : String
  first : String
  count : String
  elem : Ty

private def slot (name : String) (ty : Ty) : Slot := {name,ty,live := true}
private def loc (d : Proc) (words : List String) : Line := {location := d.location, words}

private def childWorker (name operation : String) (args locals : List Slot)
    (steps : Array (List String)) : Proc :=
  let site := s!"<mutslice.{operation}>"
  let frame := args.map (·.name)
  {name, params := ["T"], args, locals, yes := frame, no := frame,
   labels := [("refused",steps.size-1)], body := steps.map fun words => {location := site,words},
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

private structure Names where
  root : String
  first : String
  count : String
  cut : String
  size : String
  right : String
  refusal : String
  exchange : String
  swap : String

private def names (stem : String) : Names :=
  ⟨stem++"root",stem++"first",stem++"count",stem++"cut",stem++"size",stem++"right",
   stem++"refused",stem++"exchange",stem++"swap"⟩

private partial def freshPrefix (words : List String) (n := 0) : String :=
  let stem := s!"vive_exclusive_{n}_"
  if words.any fun w => (w.splitOn stem).length > 1 then freshPrefix words (n+1) else stem

private def calleeName (target name : String) : String :=
  match target.splitOn "<" with
  | _ :: args@(_ :: _) => name ++ "<" ++ String.intercalate "<" args
  | _ => name

-- Park the owner in a compaction cursor while the checked callee edits its
-- resident. Keeping the item refills exactly the slot that was taken. The
-- next unread position and the retained prefix coincide again on either exit.
private def editWorker (n : Names) (sourceName name : String) (d : Proc) : Result (Proc × ResidentCall) := do
  let item :: extra := d.args | throw "edit.call requires a resident parameter"
  unless d.foreignSymbol.isNone && !d.isMethod && (children d).isEmpty do
    throw "edit.call requires an ordinary checked resident procedure"
  unless d.args.all (fun a => a.live && d.yes.contains a.name && d.no.contains a.name) do
    throw "edit.call requires its resident and state to stay live on both exits"
  let window := [slot n.root (.buf item.ty), slot n.first .word, slot n.count .word, slot n.cut .word]
  let args := window ++ extra
  let resident : ResidentCall := {
    target := sourceName, root := 0, first := 1, count := 2, index := 3
    stateArgs := List.range' window.length extra.length }
  let cur := n.root ++ "_cursor"
  let pos := n.root ++ "_position"
  let invoke := {loc d (["call", sourceName, item.name] ++ extra.map (·.name) ++ ["->","keep_yes","keep_no"]) with
    resolvedCall := some (d.params.map Ty.var)}
  return ({d with
    name, args, locals := [{name := pos, ty := .word}, {name := cur, ty := .compact item.ty},
      {item with live := false}], yes := args.map (·.name), no := args.map (·.name),
    isPrivate := true, tabulate := none, byteMap := none, valueInputs := [], childWindows := [⟨1,2⟩],
    labels := [("keep_yes",5),("close_yes",6),("keep_no",8),("close_no",9),("restore",11),(n.refusal,12)],
    body := #[loc d ["lt",n.cut,n.count,"else",n.refusal],
      loc d ["add",pos,n.first,n.cut], loc d ["compact.open",cur,n.root,pos,"else",n.refusal],
      loc d ["compact.next",cur,item.name,"else","restore"], invoke,
      loc d ["compact.keep",cur,item.name,"else","keep_yes"],
      loc d ["compact.close",n.root,cur,"else","close_yes"], loc d ["return","ok"],
      loc d ["compact.keep",cur,item.name,"else","keep_no"],
      loc d ["compact.close",n.root,cur,"else","close_no"], loc d ["return","err"],
      loc d ["compact.close",n.root,cur,"else","restore"], loc d ["return","err"]]}, resident)

private def editTargets (scope : ProcedureScope) (n : Names) (stem : String)
    (procs : List Proc) : Result (List (String × String) × List (Proc × ResidentCall)) := do
  let mut ids := []
  let mut workers := []
  for d in procs do
    for line in d.body do
      if let "edit.call" :: target :: _ := line.words then
        let (sourceName, _) ← nameArg target
        let callee ← scope.resolve d.origin sourceName
        unless (ids.lookup callee.name).isSome do
          let name := stem ++ "edit_" ++ toString ids.length
          let worker ← (editWorker n sourceName name callee).mapError fun e => s!"{line.location}: {e}"
          ids := (callee.name,name) :: ids
          workers := worker :: workers
  return (ids,workers)

private structure PairTargets where
  nestedSplits : List String := []
  ranges : List String := []

private def pairTargets (scope : ProcedureScope) (procs : List Proc) : Result PairTargets := do
  let mut targets : PairTargets := {}
  for d in procs do
    let cs := children d
    for line in d.body do
      if let command :: target :: parent :: _ := line.words then
        let nested := command == "split.call" && cs.any (·.name == parent)
        if nested || command == "ranges.call" then
          let (name,_) ← nameArg target
          let callee ← scope.resolve d.origin name
          if nested then
            if !targets.nestedSplits.contains callee.name then
              targets := {targets with nestedSplits := callee.name :: targets.nestedSplits}
          else if !targets.ranges.contains callee.name then
            targets := {targets with ranges := callee.name :: targets.ranges}
  return targets

private def lowerLine (scope : ProcedureScope) (ids edits : List (String × String)) (n : Names)
    (d : Proc) (spans : List Child) (line : Line) : Result Line := do
  let get := fun name => (spans.find? (·.name == name)).elim
    (throw s!"expected an exclusive slice parameter, found '{name}'") pure
  match line.words with
  | "edit.call" :: target :: parent :: index :: tail =>
    let c ← get parent
    let (name,_) ← nameArg target
    let callee ← scope.resolve d.origin name
    let some worker := edits.lookup callee.name | throw "missing resident edit procedure"
    return {line with words := ["call",calleeName target worker,n.root,c.first,c.count,index] ++ tail}
  | "slice.view" :: dst :: name :: edge =>
    let c ← get name
    return {line with words := ["slice.open",dst,n.root,c.first,c.count] ++ edge}
  | "slice.exchange" :: name :: i :: item :: edge =>
    let c ← get name
    return {line with words := ["call",n.exchange++"<"++c.elem.spelling++">",n.root,c.first,c.count,i,item] ++ edge,
                       resolvedCall := some [c.elem]}
  | "slice.swap" :: name :: i :: j :: edge =>
    let c ← get name
    return {line with words := ["call",n.swap++"<"++c.elem.spelling++">",n.root,c.first,c.count,i,j] ++ edge,
                       resolvedCall := some [c.elem]}
  | "slice.reverse" :: name :: edge =>
    let c ← get name
    return {line with words := ["buffer.reverse_range",n.root,c.first,c.count] ++ edge}
  | "slice.len" :: dst :: name :: edge =>
    if let some c := spans.find? (·.name == name) then
      return {line with words := ["set",dst,c.count] ++ edge}
    return line
  | command :: target :: args =>
    if command != "call" && command != "split.call" && command != "ranges.call" then return line
    let (name,_) ← nameArg target
    let callee ← scope.resolve d.origin name
    let some internal := ids.lookup callee.name | do
      if command != "call" then throw s!"'{name}' must take two exclusive children"
      return line
    match command, children callee, args with
    | "call", [_], actual :: tail =>
      let c ← get actual
      return {line with words := ["call",calleeName target internal,n.root,c.first,c.count] ++ tail}
    | "call", [_,_], left :: right :: tail =>
      let a ← get left
      let b ← get right
      if a.name == b.name then throw s!"cannot lend the same exclusive child '{left}' twice"
      return {line with words := ["call",calleeName target internal,n.root,a.first,a.count,b.first,b.count] ++ tail}
    | "split.call", [_,_], root :: cut :: tail =>
      if let some c := spans.find? (·.name == root) then
        return {line with words := ["call",calleeName target (internal++"_split_child"),
          n.root,c.first,c.count,cut] ++ tail}
      return {line with words := ["call",calleeName target (internal++"_split"),root,cut] ++ tail}
    | "ranges.call", [_,_], root :: a :: b :: c :: e :: tail =>
      let bounds := [a,b,c,e]
      if let some parent := spans.find? (·.name == root) then
        return {line with words := ["call",calleeName target (internal++"_ranges_child"),
          n.root,parent.first,parent.count] ++ bounds ++ tail}
      return {line with words := ["call",calleeName target (internal++"_ranges"),root] ++ bounds ++ tail}
    | _, _, _ => throw s!"exclusive children of '{name}' must come from one split or a live child parameter"
  | _ => return line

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
  let tail := ordinary.map (·.name) ++ ["else",n.refusal]
  let invoke := fun (target : String) (args : List String) =>
    {loc d (["call",target] ++ args ++ tail) with resolvedCall := some (d.params.map Ty.var)}
  let bounds := #[loc d ["le",a,b,"else",n.refusal], loc d ["le",c,e,"else",n.refusal],
    loc d ["le",b,n.count,"else",n.refusal], loc d ["le",e,n.count,"else",n.refusal],
    loc d ["le",b,c,"->",pass,other]]
  let separation := #[loc d ["le",e,a,"else",n.refusal]]
  let body := bounds ++ separation ++ #[loc d ["add",n.cut,n.first,a],loc d ["sub",leftWidth,b,a],
    loc d ["add",n.right,n.first,c],loc d ["sub",rightWidth,e,c],
    invoke name [n.root,n.cut,leftWidth,n.right,rightWidth],loc d ["return","ok"],loc d ["return","err"]]
  let inside := {template with
    name := name++"_ranges_child", args := parent++ordinary
    locals := [n.cut,leftWidth,n.right,rightWidth].map fun key => {name := key, ty := .word}
    yes := outputs parent d.yes, no := outputs parent d.no, childWindows := [⟨1,2⟩]
    labels := [(other,bounds.size),(pass,bounds.size+separation.size),(n.refusal,body.size-1)], body}
  let direct := {template with
    name := name++"_ranges", args := outer++ordinary
    locals := [{name := n.size, ty := .word}]
    yes := outputs outer d.yes, no := outputs outer d.no, labels := [(n.refusal,3)]
    body := #[loc d ["buffer.len",n.size,n.root],invoke inside.name [n.root,"0",n.size,a,b,c,e],
      loc d ["return","ok"],loc d ["return","err"]]}
  return [direct,inside]

private def lowerProc (scope : ProcedureScope) (ids edits : List (String × String)) (n : Names)
    (pairs : PairTargets) (bound : List String) (d : Proc) :
    Result (List Proc) := do
  let cs := children d
  let ordinary := d.args.drop cs.length
  if ordinary.any (fun s => (element? s.ty).isSome) || d.locals.any (fun s => (element? s.ty).isSome) then
    throw "exclusive children must be leading borrowed parameters"
  for c in cs do
    unless c.live && d.yes.contains c.name && d.no.contains c.name && c.loanFrom.isNone do
      throw s!"exclusive child '{c.name}' must stay in its parameter on both exits"
  let rewrite := fun spans => d.body.mapM fun l => (lowerLine scope ids edits n d spans l).mapError fun e => s!"{l.location}: {e}"
  if cs.isEmpty then return [{d with body := ← rewrite []}]
  if d.foreignSymbol.isSome then throw "an exclusive child requires a checked callee"
  let some t := element? cs.head!.ty | throw "expected an exclusive child"
  let spans : List Child ← match cs with
    | [child] => pure [⟨child.name,n.first,n.count,t⟩]
    | [left,right] => do
      unless element? right.ty == some t do throw "the children of one split must have the same element type"
      pure [⟨left.name,n.first,n.count,t⟩,⟨right.name,n.cut,n.right,t⟩]
    | _ => throw "a scoped callee takes one child or one pair of children"
  let root := slot n.root (.buf t)
  let head := root :: spans.flatMap fun c => [slot c.first .word, slot c.count .word]
  let outputs := fun (formals : List Slot) (xs : List String) =>
    formals.map (·.name) ++ xs.filter (fun name => !cs.any (·.name == name))
  let linked ← scope.resolve d.origin d.name
  let some name := ids.lookup linked.name | throw "missing scoped callee"
  let worker := {d with
    name := name, isPrivate := true, args := head++ordinary
    yes := outputs head d.yes, no := outputs head d.no, body := ← rewrite spans}
  let worker ← if d.isMethod || bound.contains linked.name then
    ValueInputs.addGenerated worker (spans.flatMap fun c => [c.first, c.count])
    else pure worker
  let body := (ValueInputs.bodyScope worker).slots
  let windows ← spans.mapM fun c => do
    let some first := body.findIdx? (·.name == c.first) | throw "missing child start"
    let some count := body.findIdx? (·.name == c.count) | throw "missing child count"
    pure (⟨first,count⟩ : ChildWindow)
  let worker := {worker with childWindows := windows}
  if cs.length == 1 then return [worker]
  let splitHead := [root,slot n.cut .word]
  let call := {loc d (["call",name,n.root,"0",n.cut,n.cut,n.right] ++ ordinary.map (·.name) ++ ["else",n.refusal]) with
    resolvedCall := some (d.params.map Ty.var)}
  let wrapper := {d with
    name := name++"_split", isPrivate := true, isMethod := false, args := splitHead++ordinary
    locals := [{name := n.size, ty := .word},{name := n.right, ty := .word}]
    yes := outputs splitHead d.yes, no := outputs splitHead d.no
    labels := [(n.refusal,5)], valueInputs := [], tabulate := none, byteMap := none
    body := #[loc d ["buffer.len",n.size,n.root],loc d ["le",n.cut,n.size,"else",n.refusal],
      loc d ["sub",n.right,n.size,n.cut],call,loc d ["return","ok"],loc d ["return","err"]]}
  let ranges := if pairs.ranges.contains linked.name then
    rangeWrappers d wrapper n name root ordinary outputs else []
  if !pairs.nestedSplits.contains linked.name then return [worker,wrapper] ++ ranges
  let rangeHead := [root,slot n.first .word,slot n.count .word,slot n.cut .word]
  let boundary := n.first++"_end"
  let tail := ordinary.map (·.name) ++ ["else",n.refusal]
  let invoke := {call with words := ["call",name,n.root,n.first,n.cut,boundary,n.right] ++ tail}
  let reborrow := {wrapper with
    name := name++"_split_child", args := rangeHead++ordinary
    childWindows := [⟨1,2⟩]
    locals := [{name := boundary, ty := .word},{name := n.right, ty := .word}]
    yes := outputs rangeHead d.yes, no := outputs rangeHead d.no
    body := #[loc d ["le",n.cut,n.count,"else",n.refusal],loc d ["add",boundary,n.first,n.cut],
      loc d ["sub",n.right,n.count,n.cut],invoke,loc d ["return","ok"],loc d ["return","err"]]}
  return [worker,wrapper,reborrow] ++ ranges

/-- Policy bindings are checked against authored signatures. Only afterwards do
    their targets acquire the final name of an ordinary procedure or child worker. -/
structure Authored where
  scope : ProcedureScope
  targets : Std.HashMap String (String × String)

def Authored.linkMethods (authored : Authored) (finalScope : ProcedureScope)
    (methods : MethodTable) : Result MethodTable := do
  let linked := fun name => do
    let some (origin, spelling) := authored.targets[name]?
      | throw s!"missing authored method target '{name}'"
    return (← finalScope.resolve origin spelling).name
  methods.mapM fun (name, bindings) => do
    let targets ← bindings.targets.mapM fun (types, target) => do return (types, ← linked target)
    return (← linked name, {bindings with targets})

/-- Only freshly generated workers may link across their source modules. -/
def lower (p : Program) : Result (Program × List Proc × Option Authored × List (Proc × ResidentCall)) := do
  unless p.procs.any (fun d => d.args.any (fun a => (element? a.ty).isSome)) do return (p,[],none,[])
  let scope ← ProcedureScope.bind p.procs
  let words := p.procs.flatMap fun d => [d.name] ++ d.slots.map (·.name) ++ d.labels.map Prod.fst ++ d.body.toList.flatMap (·.words)
  let stem := freshPrefix words
  let n := names stem
  let ids := scope.procs.zipIdx.filterMap fun (d,i) =>
    if (children d).isEmpty then none else some (d.name,stem++"callee_"++toString i)
  let pairs ← pairTargets scope p.procs
  let (edits, editWorkers) ← editTargets scope n stem p.procs
  let bound ← p.bindings.flatMapM fun b => do
    let generic ← scope.resolve b.origin b.method "procedure"
    if (children generic).isEmpty then return []
    return [generic.name, (← scope.resolve b.origin b.target).name]
  let ps ← p.procs.mapM fun d => (lowerProc scope ids edits n pairs bound d).mapError fun e => s!"{d.location}: {e}"
  let workers := (p.procs.zip ps).flatMap fun (source, group) =>
    if (children source).isEmpty then [] else group
  let usesSwap := p.procs.any fun d => d.body.any fun l => l.words.head? == some "slice.swap"
  let operations := exchange n.exchange :: ((if usesSwap then [swap n.swap] else []) ++ editWorkers.map Prod.fst)
  let targets : Std.HashMap String (String × String) :=
    (p.procs.zip scope.procs).foldl (init := {}) fun names (source, linked) =>
      names.insert linked.name (source.origin, (ids.lookup linked.name).getD source.name)
  return ({p with procs := operations ++ ps.flatten}, operations ++ workers, some ⟨scope, targets⟩, editWorkers)

end Vive.Values.ExclusiveSlices
