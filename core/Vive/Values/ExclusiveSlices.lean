import Vive.Values.SourceScope
import Vive.Values.Aliases

/-! A synchronous split lends two disjoint mutable slices to a checked callee.
    The callee has no source name for the parked owner. Lower each child to its
    owner's slot and two scalar bounds. Only the checked exchange can access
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

private def exchange (name : String) : Proc :=
  let t := Ty.var "T"
  let args := [slot "root" (.buf t), slot "first" .word, slot "count" .word, slot "i" .word, slot "item" t]
  let line := fun words => ({location := "<mutslice.exchange>", words} : Line)
  {name,params := ["T"],args,locals := [{name := "pos", ty := .word}],yes := args.map (·.name),no := args.map (·.name),
   labels := [("refused",4)],body := #[line ["lt","i","count","else","refused"],line ["add","pos","first","i"],
     line ["buffer.exchange","root","pos","item","else","refused"],line ["return","ok"],line ["return","err"]],
   location := "<mutslice.exchange>",origin := "<mutslice>",isPrivate := true}

private structure Names where
  root : String
  first : String
  count : String
  cut : String
  size : String
  right : String
  refusal : String
  worker : String

private def names (stem : String) : Names :=
  ⟨stem++"root",stem++"first",stem++"count",stem++"cut",stem++"size",stem++"right",
   stem++"refused",stem++"exchange"⟩

private partial def freshPrefix (words : List String) (n := 0) : String :=
  let stem := s!"vive_exclusive_{n}_"
  if words.any fun w => (w.splitOn stem).length > 1 then freshPrefix words (n+1) else stem

private def calleeName (target name : String) : String :=
  match target.splitOn "<" with
  | _ :: args@(_ :: _) => name ++ "<" ++ String.intercalate "<" args
  | _ => name

private def lowerLine (scope : ProcedureScope) (ids : List (String × String)) (n : Names)
    (d : Proc) (spans : List Child) (line : Line) : Result Line := do
  let get := fun name => (spans.find? (·.name == name)).elim
    (throw s!"expected an exclusive slice parameter, found '{name}'") pure
  match line.words with
  | "slice.exchange" :: name :: i :: item :: edge =>
    let c ← get name
    return {line with words := ["call",n.worker++"<"++c.elem.spelling++">",n.root,c.first,c.count,i,item] ++ edge,
                       resolvedCall := some [c.elem]}
  | "slice.len" :: dst :: name :: edge =>
    if let some c := spans.find? (·.name == name) then
      return {line with words := ["set",dst,c.count] ++ edge}
    return line
  | command :: target :: args =>
    if command != "call" && command != "split.call" then return line
    let (name,_) ← nameArg target
    let callee ← scope.resolve d.origin name
    let some internal := ids.lookup callee.name | do
      if command == "split.call" then throw s!"'{name}' must take two exclusive children"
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
      return {line with words := ["call",calleeName target (internal++"_split"),root,cut] ++ tail}
    | _, _, _ => throw s!"exclusive children of '{name}' must come from one split or a live child parameter"
  | _ => return line

private def lowerProc (scope : ProcedureScope) (ids : List (String × String)) (n : Names) (d : Proc) :
    Result (List Proc) := do
  let cs := children d
  let ordinary := d.args.drop cs.length
  if ordinary.any (fun s => (element? s.ty).isSome) || d.locals.any (fun s => (element? s.ty).isSome) then
    throw "exclusive children must be leading borrowed parameters"
  for c in cs do
    unless c.live && d.yes.contains c.name && d.no.contains c.name && c.loanFrom.isNone do
      throw s!"exclusive child '{c.name}' must stay in its parameter on both exits"
  let rewrite := fun spans => d.body.mapM fun l => (lowerLine scope ids n d spans l).mapError fun e => s!"{l.location}: {e}"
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
  if cs.length == 1 then return [worker]
  let splitHead := [root,slot n.cut .word]
  let call := {loc d (["call",name,n.root,"0",n.cut,n.cut,n.right] ++ ordinary.map (·.name) ++ ["else",n.refusal]) with
    resolvedCall := some (d.params.map Ty.var)}
  let wrapper := {d with
    name := name++"_split", isPrivate := true, args := splitHead++ordinary
    locals := [{name := n.size, ty := .word},{name := n.right, ty := .word}]
    yes := outputs splitHead d.yes, no := outputs splitHead d.no
    labels := [(n.refusal,5)], valueInputs := [], tabulate := none, byteMap := none
    body := #[loc d ["buffer.len",n.size,n.root],loc d ["le",n.cut,n.size,"else",n.refusal],
      loc d ["sub",n.right,n.size,n.cut],call,loc d ["return","ok"],loc d ["return","err"]]}
  return [worker,wrapper]

/-- Only freshly generated workers may link across their source modules.
    The caller receives the ordinary source scope separately. -/
def lower (p : Program) : Result (Program × List Proc × Option ProcedureScope) := do
  unless p.procs.any (fun d => d.args.any (fun a => (element? a.ty).isSome)) do return (p,[],none)
  let scope ← ProcedureScope.bind p.procs
  let words := p.procs.flatMap fun d => [d.name] ++ d.slots.map (·.name) ++ d.labels.map Prod.fst ++ d.body.toList.flatMap (·.words)
  let stem := freshPrefix words
  let n := names stem
  let ids := scope.procs.zipIdx.filterMap fun (d,i) =>
    if (children d).isEmpty then none else some (d.name,stem++"callee_"++toString i)
  let ps ← p.procs.mapM fun d => (lowerProc scope ids n d).mapError fun e => s!"{d.location}: {e}"
  let workers := (p.procs.zip ps).flatMap fun (source, group) =>
    if (children source).isEmpty then [] else group
  let swap := exchange n.worker
  return ({p with procs := swap :: ps.flatten}, swap :: workers, some scope)

end Vive.Values.ExclusiveSlices
