-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.CallPlan
import Vive.Identifier
import Vive.Source.Targets

namespace Vive.Surface.Export
open Source

private abbrev Names := Std.HashMap String String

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

private def splitLocals (d : Declaration) : List String × Array Line := Id.run do
  let mut names := []
  let mut i := 0
  while i < d.body.size do
    let "locals" :: xs := d.body[i]!.words | break
    names := names ++ xs.filter (· != "-")
    i := i+1
  return (names,d.body.extract i d.body.size)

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

private structure State where
  locals : Array String := #[]
  occupied : Std.HashSet String := {}
  body : Array Line := #[]
  -- A scalar callee's words are vacant again after either return. Sister call sites
  -- in the same caller can use the same physical frame, including sites inside loops.
  vacantWords : List String := []
  serial : Nat := 0
  deriving Inhabited

private abbrev Build := StateT State (Except String)

private def fresh (kind : String) : Build String := do
  let s ← get
  let mut i := s.serial
  let mut name := s!"_inl_{kind}{i}"
  while s.occupied.contains name do
    i := i+1
    name := s!"_inl_{kind}{i}"
  set {s with serial := i+1,occupied := s.occupied.insert name}
  return name

private def push (line : Line) : Build Unit := do
  let s ← get
  if s.body.size >= CallPlan.instructions then throw "generated instruction budget exceeded"
  set {s with body := s.body.push line}

private def pushWords (line : Line) (words : List String) := push {line with content := .text words}
private def label (line : Line) (name : String) := pushWords line [name ++ ":"]

private def home (spelling : String) (formals : Nat) : Build Unit := do
  let s ← get
  if formals+s.locals.size >= CallPlan.frameSlots then throw "generated slot budget exceeded"
  set {s with locals := s.locals.push spelling}

private def frameWord (formals : Nat) : Build String := do
  if let n :: rest := (← get).vacantWords then
    modify fun state => {state with vacantWords := rest}
    return n
  let n ← fresh "w"
  home (n ++ ":word") formals
  return n

private def partition (ws : List String) := ws.span fun w => w != "?" && w != "->" && w != "else"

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

private structure Expansion where
  declarations : Std.HashMap String Declaration
  selected : Std.HashSet String
  symbols : Names
  formalCount : Nat
  entryChecks : Std.HashMap String Std.Range
  deriving Inhabited

private def safeActuals (formals : List Formal) (actuals : List String) :=
  actuals.length == formals.length && actuals.all (fun n => Vive.Identifier.valid n true || n.toNat?.isSome) &&
    formals.all (fun f => f.type.isSome) &&
    (formals.zip actuals).all (fun (f,a) => !a.toNat?.isSome || (f.live && f.byValue && f.type == some "word"))

/-- Frame boundaries are required for projected call actuals and dispatched workers.
    Scalar/value calls use the same already elaborated operations as a shared procedure. -/
def plainCall? (d : Declaration) (raw : List String) (types : Names) (windows : Std.HashSet String) : Bool :=
  let args := (partition raw).1
  let formals := d.procedure.get!.frame.formals
  -- A call can reborrow an editable byte root as readonly or pass a freshly opened
  -- word span. Both cases need the Core callee's physical access boundary.
  safeActuals formals args && (formals.zip args).all (fun (formal,actual) =>
    !(formal.type == some "bytes" && types[actual]? == some "mutbytes") &&
    !(formal.type == some "span" && windows.contains actual)) &&
    !(d.body.any fun ln =>
      let ins := (Source.statement ln.words).2
      ins.head?.any (["cleanup","tabulate","tail","match","bind","fork"].contains ·))

private partial def expand (ctx : Expansion) (d : Declaration) (slots : Names)
    (ret : Option (String × String)) : Build Unit := do
  let (homes,raw) := splitLocals d
  -- At an inlined Surface call the argument expressions have already established
  -- the logical signature. A retained frame still checks each raw ABI argument.
  let body := match ret, ctx.entryChecks[d.procedure.get!.name]? with
    | some _,some checks => raw.extract 0 checks.start ++ raw.extract checks.stop raw.size
    | _,_ => raw
  let types := homes.foldl (init := Std.HashMap.ofList (d.procedure.get!.frame.formals.filterMap
    fun f => f.type.map (f.name,·))) fun a spec =>
    match spec.splitOn ":" with | [n,t] => a.insert (bare n) t | _ => a
  let windows := body.foldl (init := ({} : Std.HashSet String)) fun found ln =>
    match (Source.statement ln.words).2 with | "span.open" :: child :: _ => found.insert child | _ => found
  let mut labels : Names := {}
  if ret.isSome then
    for ln in body do
      if let some n := (Source.statement ln.words).1 then labels := labels.insert n (← fresh "b")
  for ln in body do
    let (mark,ins) := Source.statement ln.words
    if let some n := mark then label ln (labels.getD n n)
    if ins.isEmpty then continue
    if let ["return",outcome] := ins then
      if let some (yes,no) := ret then
        pushWords ln ["jump",if outcome == "ok" then yes else no]
        continue
    if let "call" :: to :: params := ins then
      if let some child := ctx.declarations[to]? then
        if ctx.selected.contains to && plainCall? child params types windows then
          let (args,es) := partition params
          let argv := args.map (operand slots)
          let branches := exits labels ret es
          let done_ ← fresh "done"
          let (yes,no) ← match branches with
            | ["->",yes,no] => pure (yes,no)
            | ["->",both] => pure (both,both)
            | ["else",no] => pure (done_,no)
            | ["?"] => do let no ← fresh "err"; pure (done_,no)
            | [] => pure (done_,done_)
            | _ => throw "invalid call continuation"
          let mut bindings : Names := {}
          let mut copies := #[]
          for (f,a) in child.procedure.get!.frame.formals.zip argv do
            if f.byValue && f.type == some "word" then
              let n ← frameWord ctx.formalCount
              pushWords ln ["set",n,a]
              bindings := bindings.insert f.name n
              copies := copies.push n
            else bindings := bindings.insert f.name a
          -- A scalar local can be forgotten by return. Any call used inside a loop
          -- must nevertheless start the next invocation with that local vacant.
          let (childLocals,_) := splitLocals child
          let mut localBindings := bindings
          for spec in childLocals do
            let name := slotName spec
            let n ← if (spec.splitOn ":").drop 1 == ["word"] then do
              let n ← frameWord ctx.formalCount
              copies := copies.push n
              pure n
            else fresh "s"
            localBindings := localBindings.insert name n
          for spec in childLocals do
            unless (spec.splitOn ":").drop 1 == ["word"] do
              home (qualifyType localBindings spec) ctx.formalCount
          let cleanOk ← fresh "ok"; let cleanErr ← fresh "err"
          -- The child installs locals once, alpha-renaming borrowed origins with them.
          -- Destination formals remain caller-owned across either return.
          expand ctx child localBindings (some (cleanOk,cleanErr))
          for (cleanup,dest) in [(cleanOk,yes),(cleanErr,no)] do
            label ln cleanup
            for n in copies do pushWords ln ["clear",n]
            pushWords ln ["jump",dest]
          if branches == ["?"] then label ln no; pushWords ln ["return","err"]
          if yes == done_ || no == done_ then label ln done_
          modify fun state => {state with vacantWords := copies.toList ++ state.vacantWords}
          continue
    pushWords ln (operands slots labels ctx.symbols ret ins)

def rebuild (d : Declaration) (symbols : Names) (decls : Std.HashMap String Declaration)
    (selected : Std.HashSet String) (isPrivate : Bool)
    (entryChecks : Std.HashMap String Std.Range := {}) : Except String Declaration := do
  let p := d.procedure.get!
  let name := symbols.getD p.name p.name
  let head := d.words.drop 2
  let header := {d.header with content := (if isPrivate then ["private"] else []) ++ ["proc",name] ++ head}
  let (locals,body) := splitLocals d
  if selected.isEmpty then
    let body := d.body.map fun ln =>
      {ln with content := Id.run <| Source.Targets.mapInstruction ln.content fun n => pure (symbols.getD n n)}
    return {d with header,body,procedure := some {p with name}}
  let occupied := Std.HashSet.ofList ((p.frame.formals.map (·.name)) ++ locals.map slotName ++
    body.toList.filterMap fun ln => (Source.statement ln.words).1)
  let formals := p.frame.formals.length
  let (_,s) ← (expand ⟨decls,selected,symbols,formals,entryChecks⟩ d {} none).run {locals := locals.toArray,occupied}
  let homes := if s.locals.isEmpty then #[] else #[{d.header with content := "locals"::s.locals.toList}]
  return {d with header,body := homes ++ s.body, procedure := some {p with name}}

end Vive.Surface.Export
