-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Zipped
import Vive.Source.TypeGroups
import Vive.Surface.CallPlan
import Vive.Surface.NameSupply
import Vive.Surface.Pass.Recursion
import Vive.Identifier
import Vive.Source.Targets

namespace Vive.Surface.Export
open Source

abbrev Names := Std.HashMap String String

private def memberChar (c : Char) := c.isAlphanum || c == '_' || c == '-'

/-- A call-local slice or projected place contains slot names inside one Core token. -/
private def operand (names : Names) (s : String) : String := Id.run do
  if let some x := names[s]? then return x
  if !s.contains '[' && !s.contains '.' && !s.contains '@' && !s.contains '|' && !s.contains '&' then return s
  let mut out := ""
  let mut word := ""
  for c in s.toList do
    if memberChar c then word := word.push c
    else
      out := (out ++ names.getD word word).push c
      word := ""
  return out ++ names.getD word word

private def bare (n : String) := if n.endsWith "?" then n.dropRight 1 else n

private def slotName (spelling : String) := bare ((spelling.splitOn ":").headD "")

def slotNames (frame : Signature) (locals : List String) :=
  frame.formals.map Formal.name ++ locals.map slotName

/-- Gather the initial unlabelled local declarations in source order. -/
def leadingLocals (body : Array Line) (i : Nat) (names : List String) : List String × Nat :=
  if h : i < body.size then
    match Source.statement body[i].words with
    | (none,"locals" :: xs) =>
      let names := (sharedTypes (xs.filter (· != "-"))).reverseAux names
      leadingLocals body (i+1) names
    | _ => (names.reverse,i)
  else (names.reverse,i)
termination_by body.size-i

def splitLocals (d : Declaration) : List String × Array Line :=
  let (names,i) := leadingLocals d.body 0 []
  (names,d.body.extract i d.body.size)

private def qualifyType (rename : Names) (spelling : String) : String :=
  let xs := spelling.splitOn ":"
  let head := xs.headD ""
  let n := bare head
  let id := rename.getD n n ++ (if head.endsWith "?" then "?" else "")
  -- Dependencies in a type occur after @; the type name stays nominal.
  let rewrite := fun (ty : String) =>
    let parts := ty.splitOn "@"
    String.intercalate "@" (parts.take 1 ++ (parts.drop 1).map (operand rename))
  String.intercalate ":" (id :: (xs.drop 1).map rewrite)

private def partition (ws : List String) := ws.span fun w => w != "?" && w != "->" && w != "else"

private def safeActuals (formals : List Formal) (actuals : List String) :=
  actuals.length == formals.length && actuals.all (fun n => Vive.Identifier.valid n true || n.toNat?.isSome) &&
    formals.all (fun f => f.type.isSome) &&
    Analysis.Zipped.all formals actuals (fun f a => !a.toNat?.isSome || (f.live && f.byValue && f.type == some "word"))

/-- Frame boundaries are required for projected call actuals and dispatched workers.
    Scalar/value calls use the same already elaborated operations as a shared procedure. -/
def plainCall? (d : Declaration) (raw : List String) (types : Names) (windows : Std.HashSet String) : Bool :=
  let args := (partition raw).1
  let formals := d.procedure.get!.frame.formals
  -- A call can reborrow an editable byte root as readonly or pass a freshly opened
  -- word span. Both cases need the Core callee's physical access boundary.
  safeActuals formals args && Analysis.Zipped.all formals args (fun formal actual =>
    !(formal.type == some "bytes" && types[actual]? == some "mutbytes") &&
    !(formal.type == some "span" && windows.contains actual)) &&
    !(d.body.any fun ln =>
      let ins := (Source.statement ln.words).2
      ins.head?.any (["cleanup","tabulate","tail","match","bind","fork"].contains ·))

namespace Inlining

structure State where
  locals : Array String := #[]
  occupied : Std.HashSet String := {}
  body : Array Line := #[]
  -- A scalar callee's words are vacant again after either return. Sister call sites
  -- in the same caller can use the same physical frame, including sites inside loops.
  vacantWords : List String := []
  serial : Nat := 0
  deriving Inhabited

abbrev Build := Pass State

def fresh (kind : String) : Build String := do
  let s ← get
  let (i,name) := NameSupply.first s.occupied.contains ("_inl_" ++ kind) s.serial
  set {s with serial := i+1,occupied := s.occupied.insert name}
  return name

def push (line : Line) : Build Unit := do
  let s ← get
  set {s with body := s.body.push line}

def pushWords (line : Line) (words : List String) := push {line with content := .text words}
def label (line : Line) (name : String) := pushWords line [name ++ ":"]

def home (spelling : String) : Build Unit := do
  let s ← get
  set {s with locals := s.locals.push spelling}

def frameWord : Build String := do
  if let n :: rest := (← get).vacantWords then
    modify fun state => {state with vacantWords := rest}
    return n
  let n ← fresh "w"
  home (n ++ ":word")
  return n

private def exits (labels : Names) (ret : Option (String × String)) (edge : List String) : List String :=
  match edge with
  | ["?"] => ret.elim edge fun (_,err) => ["else",err]
  | first :: more => first :: more.map (fun n => labels.getD n n)
  | [] => []

/-- Slot renaming touches operands only. A callee name and instruction spelling need no
    alpha-conversion. Branch targets use the label namespace. -/
private def operands (slots labels symbols : Names) (ret : Option (String × String))
    (ins : List String) : List String := Id.run do
  let (args,edges) := partition ins
  let edge := exits labels ret edges
  let slot := operand slots
  let positions := Source.Targets.indices args
  let located := args.zipIdx.map fun (n,i) =>
    if positions.contains i then
      let f := Source.Targets.name n
      symbols.getD f f ++ n.drop f.length
    else if i == 0 then n else slot n
  let args := match args with
    | ["jump",target] => ["jump",labels.getD target target]
    | "branch" :: ts => "branch" :: ts.map (fun k => labels.getD k k)
    | [op@"field",out,source,path] | [op@"ref.field",out,source,path] => [op,slot out,slot source,path]
    | op@"case" :: place :: tag :: xs | op@"inject" :: place :: tag :: xs => op::slot place::tag::xs.map slot
    | _ => located
  return args ++ edge

structure Context where
  declarations : Std.HashMap String Declaration
  selected : Std.HashSet String
  symbols : Names
  entryChecks : Std.HashMap String Std.Range
  deriving Inhabited

abbrev Targets := String × String

def contents (ctx : Context) (d : Declaration) (ret : Option Targets) :=
  let (homes,raw) := splitLocals d
  -- At an inlined Surface call the argument expressions have already established
  -- the logical signature. A retained frame still checks each raw ABI argument.
  let body := match ret, ctx.entryChecks[d.procedure.get!.name]? with
    | some _,some checks => raw.extract 0 checks.start ++ raw.extract checks.stop raw.size
    | _,_ => raw
  (homes,body)

structure Frame where
  slots : Names
  ret : Option Targets
  labels : Names
  types : Names
  windows : Std.HashSet String

def relabel (labels : Names) (ln : Line) : Build Names := do
  let some n := (Source.statement ln.words).1 | return labels
  return labels.insert n (← fresh "b")

def activate (d : Declaration) (homes : List String) (body : Array Line) (slots : Names) (ret : Option Targets) : Build Frame := do
  let types := homes.foldl (init := Std.HashMap.ofList (d.procedure.get!.frame.formals.filterMap
    fun f => f.type.map (f.name,·))) fun a spec =>
    match spec.splitOn ":" with | [n,t] => a.insert (bare n) t | _ => a
  let windows := body.foldl (init := ({} : Std.HashSet String)) fun found ln =>
    match (Source.statement ln.words).2 with | "span.open" :: child :: _ => found.insert child | _ => found
  let labels ← if ret.isSome then body.foldlM relabel {} else pure {}
  return ⟨slots,ret,labels,types,windows⟩

structure Bindings where
  slots : Names := {}
  copies : Array String := #[]

@[inline] def bindFormal (ln : Line) (b : Bindings) (arg : Formal × String) : Build Bindings := do
  let (f,a) := arg
  if f.byValue && f.type == some "word" then
    let n ← frameWord
    pushWords ln ["set",n,a]
    return ⟨b.slots.insert f.name n,b.copies.push n⟩
  return {b with slots := b.slots.insert f.name a}

def scalar (spec : String) := (spec.splitOn ":").drop 1 == ["word"]

/-- A scalar local is vacant again at the next invocation, including inside a loop. -/
@[inline] def bindLocal (b : Bindings) (spec : String) : Build Bindings := do
  let name := slotName spec
  if scalar spec then
    let n ← frameWord
    return ⟨b.slots.insert name n,b.copies.push n⟩
  return {b with slots := b.slots.insert name (← fresh "s")}

def install (bindings : Names) (spec : String) : Build Unit := do
  unless scalar spec do home (qualifyType bindings spec)

def arguments (ln : Line) (d : Declaration) (argv : List String) : Build Bindings := do
  let b ← (d.procedure.get!.frame.formals.zip argv).foldlM (bindFormal ln) {}
  let homes := (splitLocals d).1
  let all ← homes.foldlM bindLocal b
  homes.forM (install all.slots)
  return all

structure Call where
  bindings : Bindings
  exits : Targets
  cleanup : Targets
  propagate : Bool
  done_ : Option String

def destinations (branches : List String) (done_ : String) : Build Targets := do
  match branches with
  | ["->",yes,no] => return (yes,no)
  | ["->",both] => return (both,both)
  | ["else",no] => return (done_,no)
  | ["?"] => return (done_,←fresh "err")
  | [] => return (done_,done_)
  | _ => throw "invalid call continuation"

/-- Install the child locals once, alpha-renaming borrowed origins with
    them. Destination formals remain caller-owned across either return. -/
def enter (f : Frame) (ln : Line) (child : Declaration) (params : List String) : Build Call := do
  let (args,es) := partition params
  let argv := args.map (operand f.slots)
  let branches := exits f.labels f.ret es
  let done_ ← fresh "done"
  let (yes,no) ← destinations branches done_
  let bindings ← arguments ln child argv
  let cleanOk ← fresh "ok"
  let cleanErr ← fresh "err"
  return ⟨bindings,(yes,no),(cleanOk,cleanErr),branches == ["?"],if yes == done_ || no == done_ then some done_ else none⟩

def cleanup (ln : Line) (copies : Array String) (target next : String) : Build Unit := do
  label ln target
  copies.forM fun n => pushWords ln ["clear",n]
  pushWords ln ["jump",next]

def retire (ln : Line) (call : Call) : Build Unit := do
  let copies := call.bindings.copies
  cleanup ln copies call.cleanup.1 call.exits.1
  cleanup ln copies call.cleanup.2 call.exits.2
  if call.propagate then
    label ln call.exits.2
    pushWords ln ["return","err"]
  if let some done_ := call.done_ then label ln done_
  modify fun state => {state with vacantWords := copies.toList ++ state.vacantWords}

def eligible (ctx : Context) (f : Frame) (ins : List String) : Option (Declaration × List String) := do
  let "call" :: to :: params := ins | none
  let child ← ctx.declarations[to]?
  guard (ctx.selected.contains to && plainCall? child params f.types f.windows)
  return (child,params)

def prefixLine (ln : Line) (f : Frame) (name : Option String) : Build Unit := do
  if let some n := name then label ln (f.labels.getD n n)

def copyLine (ctx : Context) (f : Frame) (ln : Line) (ins : List String) : Build Unit := do
  unless ins.isEmpty do
    let words := match ins,f.ret with
      | ["return",result],some (yes,no) => ["jump",if result == "ok" then yes else no]
      | _,_ => operands f.slots f.labels ctx.symbols f.ret ins
    pushWords ln words

def prepare (ctx : Context) (f : Frame) (ln : Line) : Build (Option (Declaration × Call)) := do
  let (mark,ins) := Source.statement ln.words
  prefixLine ln f mark
  if let some (d,params) := eligible ctx f ins then return some (d,←enter f ln d params)
  copyLine ctx f ln ins
  return none

open scoped Pass.Recursion in
def expand (ctx : Context) (d : Declaration) (slots : Names) (ret : Option Targets) : Build Unit := do
  let (homes,body) := contents ctx d ret
  let f ← activate d homes body slots ret
  body.forM fun ln => do
    if let some (child,call) ← prepare ctx f ln then
      expand ctx child call.bindings.slots (some call.cleanup)
      retire ln call
partial_fixpoint

def initial (d : Declaration) : State :=
  let (locals,body) := splitLocals d
  let occupied := Std.HashSet.ofList (slotNames d.procedure.get!.frame locals ++
    body.toList.filterMap fun ln => (Source.statement ln.words).1)
  {locals := locals.toArray,occupied}

def assembled (d : Declaration) (s : State) :=
  let homes := if s.locals.isEmpty then #[] else #[{d.header with content := "locals"::s.locals.toList}]
  homes ++ s.body

def renamed (d : Declaration) (symbols : Names) :=
  d.body.map fun ln =>
    {ln with content := Id.run <| Source.Targets.mapInstruction ln.content fun n => pure (symbols.getD n n)}

def emit (ctx : Context) (d : Declaration) : Except String (Array Line) := do
  if ctx.selected.isEmpty then return renamed d ctx.symbols
  let (_,s) ← (expand ctx d {} none).finish (initial d)
  return assembled d s

end Inlining

/-- Give a materialized body its exported name and visibility. -/
def definition (d : Declaration) (symbols : Names) (isPrivate : Bool) (body : Array Line) : Declaration :=
  let p := d.procedure.get!
  let name := symbols.getD p.name p.name
  let head := d.words.drop 2
  let header := {d.header with content := (if isPrivate then ["private"] else []) ++ ["proc",name] ++ head}
  {d with header,body,procedure := some {p with name}}

def rebuild (d : Declaration) (symbols : Names) (decls : Std.HashMap String Declaration)
    (selected : Std.HashSet String) (isPrivate : Bool)
    (entryChecks : Std.HashMap String Std.Range := {}) : Except String Declaration := do
  let body ← Inlining.emit ⟨decls,selected,symbols,entryChecks⟩ d
  return definition d symbols isPrivate body

end Vive.Surface.Export
