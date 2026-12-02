-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Frame

/-! Interpret explicit framed statements independently of Frame.lower.
    Control edges come from source labels, branches and loops. The shared
    typed opcode decoder supplies the meaning of named primitives. -/
namespace Vive.Compiler.Correspondence.Frame
open Core
open Surface (Parse peek peekAt take accept expect)

private inductive Edge where
  | next | refuse | label (name : String) | pc (index : Nat)
  deriving Inhabited

private inductive Row where
  | ret (ok : Bool)
  | fault
  | jump (to : Edge)
  | act (op : String) (args : List String) (call_ : Bool) (yes no : Edge)
  deriving Inhabited

private structure Listing where
  labels : Std.HashMap String Nat := {}
  locals : Std.HashMap Nat (Array Slot) := {}
  code : Array Row := #[]
  openEdge : Bool := false
  words : Std.HashMap Nat (Array String) := {}
  variants : Std.HashMap String String := {}
  deriving Inhabited

private def Listing.add (l : Listing) (r : Row) := {l with code := l.code.push r,openEdge := false}
private def Listing.fallsThrough (l : Listing) :=
  l.openEdge || !l.code.back?.any (fun r => r matches .jump _ | .ret _ | .fault)

private def operation (s : Source) : Parse (String × List String × Bool) := do
  let invoke ← accept "invoke"
  let name ← Surface.Frame.parseWord ["("]
  let args ← Surface.Frame.parseArguments
  let proc := (name.splitOn "<").head!
  return (name,args,invoke || (s.body.logical.isSome && (s.resolve proc).isSome))

private def edge : Parse (Edge × Edge) := do
  if ← accept "?" then return (.next,.refuse)
  if ← accept "else" then return (.next,.label (← take).text)
  if ← accept "->" then
    let y := (← take).text
    let z ← if ← accept "," then pure (← take).text else pure y
    return (.label y,.label z)
  discard <| accept "either"
  return (.next,.next)

private def Listing.word (l : Listing) (n : String) :=
  {l with words := l.words.alter l.code.size fun xs => some ((xs.getD #[]).push n)}

private def Listing.mark (l : Listing) (label : String) :=
  {l with labels := l.labels.insert label l.code.size,openEdge := true}

private def Listing.tmp (l : Listing) := s!"(temporary {l.code.size})"

private def scalar (s : Source) (l : Listing) (e : Surface.Expr) (dst : Option String := none) :
    Result (Listing × String) := do
  let copy := fun n => match dst with
    | none => (l,n)
    | some target => (l.add (.act "set" [target,n] false .next .next),target)
  match e with
  | .name n => return copy n.text
  | .literal _ w => return copy (toString w)
  | .field (.name root) field =>
    let out := dst.getD l.tmp
    return ((l.word out).add (.act "read.place" [out,root.text,field.text] false .next .next),out)
  | .binary op a b =>
    let wrapping := s.body.logical.any (·.arithmetic == .wrapping)
    let opcode ← match op.text with
      | "+%" => pure "add" | "-%" => pure "sub" | "*%" => pure "mul"
      | "^" => pure "xor" | "&" => pure "and" | "|" => pure "or"
      | ">>%" => pure "shr" | "<<%" => pure "shl"
      | ">>" =>
        if wrapping then pure "shr" else do
          let .literal _ count := b | throw "dynamic checked shift"
          unless count < 64 do throw "checked shift count"
          pure "shr"
      | "+" | "-" | "*" | "<<" =>
        unless wrapping do throw "checked word arithmetic needs an expression proof"
        pure (if op.text == "+" then "add" else if op.text == "-" then "sub" else
          if op.text == "*" then "mul" else "shl")
      | _ => throw "unsupported framed scalar"
    let l := dst.elim l l.word
    let (l,x) ← scalar s l a
    let (l,y) ← scalar s l b
    let out := dst.getD l.tmp
    return (l.add (.act opcode [out,x,y] false .next .next),out)
  | _ => throw "unsupported framed operand"
termination_by sizeOf e

private def predicate (s : Source) (l : Listing) (e : Surface.Expr) (yes no : Edge) : Result Listing := do
  match e with
  | .binary cmp a b =>
    let pass := s!"(right {cmp.line}:{cmp.column})"
    if cmp.text == "||" then
      let l ← predicate s l a yes (.label pass)
      return ← predicate s (l.mark pass) b yes no
    if cmp.text == "&&" then
      let l ← predicate s l a (.label pass) no
      return ← predicate s (l.mark pass) b yes no
    let (l,x) ← scalar s l a
    let (l,y) ← scalar s l b
    let op ← match cmp.text with
      | "==" => pure (.act "eq" [x,y] false yes no)
      | "!=" => pure (.act "eq" [x,y] false no yes)
      | "<" => pure (.act "lt" [x,y] false yes no)
      | ">" => pure (.act "lt" [y,x] false yes no)
      | "<=" => pure (.act "le" [x,y] false yes no)
      | ">=" => pure (.act "le" [y,x] false yes no)
      | _ => throw "unsupported framed comparison"
    return l.add op
  | .unary t body =>
    unless t.text == "!" do throw "expected negation"
    predicate s l body no yes
  | _ =>
    let (l,n) ← scalar s l e
    return l.add (.act "lt" ["0",n] false yes no)
termination_by sizeOf e

private def condition (s : Source) (l : Listing) (yes no : Edge) : Parse Listing := do
  if ← accept "try" then
    let (name,args,call_) ← operation s
    return l.add (.act name args call_ yes no)
  liftM <| predicate s l (← Surface.expression) yes no

/-- A disjunction in a guard produces a word via short-circuit branches.
    The zero value takes the guard's refusal edge. -/
private def test (s : Source) (l : Listing) (e : Surface.Expr) (reject : Edge) : Result Listing := do
  if let .binary token .. := e then
    if token.text == "||" || token.text == "&&" then
      let v := l.tmp
      let yes := v ++ "true"
      let no := v ++ "false"
      let join := v ++ "join"
      let l ← predicate s (l.word v) e (.label yes) (.label no)
      let l := (l.mark yes).add (.act "set" [v,"1"] false .next .next)
      let l := (l.add (.jump (.label join))).mark no
      let l := l.add (.act "set" [v,"0"] false .next .next)
      return (l.mark join).add (.act "lt" ["0",v] false .next reject)
  predicate s l e .next reject

private def indexed : Parse Bool := do
  return (← peekAt 1).text == "[" || ((← peekAt 1).text == "." && (← peekAt 3).text == "[")

private def access : Parse (String × String × String) := do
  let view := (← take).text
  let layout ← if ← accept "." then pure (← take).text else pure "u8"
  expect "["
  let index := (← take).text
  expect "]"
  return (view,index,layout)

private def assign (s : Source) (l : Listing) (dst : String) : Parse Listing := do
  let plain := fun op args => l.add (.act op args false .next .next)
  if ← accept "move" then return plain "move" [(← take).text,dst]
  if ← accept "&" then
    let parts := (← Surface.Frame.parseWord [";"]).splitOn "."
    return plain "borrow.place" (dst :: parts)
  if ← indexed then
    let (view,index,layout) ← access
    discard <| accept "?"
    return l.add (.act "bytes.read" [dst,view,index,layout] false .next .refuse)
  if (← peekAt 1).text == "." then
    let parts := (← Surface.Frame.parseWord [";"]).splitOn "."
    return plain "read.place" (dst :: parts)
  let expr ← Surface.expression
  if let .call tag args := expr then
    let fields ← args.toList.mapM fun arg => do
      let .unary op (.name v) := arg | throw "expected an explicitly transferred variant payload"
      unless op.text == "move" do throw "expected an explicitly transferred variant payload"
      pure v.text
    let tmp := l.tmp
    let l := {l with variants := l.variants.insert tmp dst}
    let l := l.add (.act "inject" (tmp :: tag.text :: fields) false .next .next)
    return l.add (.act "move" [tmp,dst] false .next .next)
  let (l,_) ← scalar s l expr (some dst)
  return l

private def statement (s : Source) (l : Listing) : Parse Listing := do
  let head := (← peek).text
  if (← peekAt 1).text == ":" then
    discard take
    expect ":"
    return {l with labels := l.labels.insert head l.code.size,openEdge := true}
  let mut l := l
  if head == "return" || head == "fail" then
    discard take
    if let some exit_ := s.body.logical then
      let ok := head == "return"
      if (← peek).text != ";" then
        match if ok then exit_.success else exit_.failure with
        | [dst] =>
          if (← peek).text == dst && (← peekAt 1).text == ";" then discard take
          else l ← assign s l dst
        | destinations =>
          let mut written := []
          for (dst,i) in destinations.zipIdx do
            if i != 0 then expect ","
            let value := (← take).text
            if written.contains value then throw "overlapping tuple return"
            if dst != value then
              l := l.add (.act "set" [dst,value] false .next .next)
              written := dst :: written
      l := l.add (.ret ok)
    else
      let arm := (← take).text
      unless ["ok","err"].contains arm do throw "unknown framed return"
      l := l.add (.ret (arm == "ok"))
  else if head == "let" then
    discard take
    repeat
      let n := (← take).text
      discard <| accept "?"
      expect ":"
      let ty ← Surface.Frame.parseWord [",",";","="]
      let slot ← s.slot n ty false
      l := {l with locals := l.locals.alter l.code.size fun xs => some ((xs.getD #[]).push slot)}
      if ← accept "=" then l ← assign s l n
      unless ← accept "," do break
  else if s.body.logical.isSome && ["clear","drop"].contains head &&
      !["(","="].contains (← peekAt 1).text then
    discard take
    repeat
      l := l.add (.act head [(← take).text] false .next .next)
      unless ← accept "," do break
  else if head == "goto" then
    discard take
    l := l.add (.jump (.label (← take).text))
  else if head == "guard" then
    discard take
    let mut checks := #[← Surface.expression]
    while ← accept "," do checks := checks.push (← Surface.expression)
    let reject ← if ← accept "else" then pure (.label (← take).text) else pure Edge.refuse
    for e in checks do l ← test s l e reject
  else if ← indexed then
    let (view,index,layout) ← access
    expect "="
    let (state,value) ← scalar s l (← Surface.expression)
    l := state.add (.act "bytes.write" [view,index,layout,value] false .next .refuse)
  else if (← peekAt 1).text == "=" then
    discard take
    expect "="
    l ← assign s l head
  else
    let (op,args,call_) ← operation s
    let (yes,no) ← edge
    if call_ then
      let mut places := #[]
      for arg in args do
        if (← wordLiteral? arg).isSome then
          let tmp := l.tmp
          l := l.add (.act "set" [tmp,arg] false .next .next)
          places := places.push tmp
        else places := places.push arg
      l := l.add (.act op places.toList true yes no)
    else if s.body.logical.isSome && ["clear","drop"].contains op && args.length > 1 then
      for x in args do l := l.add (.act op [x] false .next .next)
    else if op == "fault" && args.isEmpty then l := l.add .fault
    else l := l.add (.act op args false yes no)
  expect ";"
  return l

private def block (s : Source) (l : Listing) : Nat → Parse Listing
  | 0 => throw "unterminated framed block"
  | k+1 => do
    if ← accept "}" then return l
    let head := (← peek).text
    if head != "if" && head != "while" then
      return ← block s (← statement s l) k
    discard take
    let start := l.code.size
    let yes := s!"(yes {start})"
    let no := s!"(no {start})"
    let join := s!"(join {start})"
    let branch ← condition s l (.label yes) (.label no)
    expect "{"
    let then_ ← block s (branch.mark yes) k
    if head == "while" then
      let then_ := if then_.fallsThrough then then_.add (.jump (.pc start)) else then_
      return ← block s (then_.mark no) k
    unless ← accept "else" do return ← block s (then_.mark no) k
    let fall := then_.fallsThrough
    let then_ := if fall then then_.add (.jump (.label join)) else then_
    expect "{"
    let both ← block s (then_.mark no) k
    block s (if fall then both.mark join else both) k

private def read (s : Source) : Result Listing := do
  let parser : Parse Listing := do
    expect "{"
    let l ← block s {} s.body.tokens.size
    expect "<eof>"
    return if s.body.logical.isSome && l.fallsThrough then l.add (.ret true) else l
  return (← Surface.Pass.finish parser {path := "<frame>",tokens := s.body.tokens,logicalFrame := s.body.logical.isSome}).1

private def destination (l : Listing) (base pc fail : Nat) : Edge → Result Nat
  | .next => pure (pc+1)
  | .refuse => pure (base+fail)
  | .pc i => pure (base+i)
  | .label n => (l.labels[n]?).elim (.error s!"unknown framed label '{n}'") fun i => pure (base+i)

private def request (s : Source) (op : String) : Result ProcInstance := do
  let (n,ts) ← Surface.Frame.qualifiedApplication (s.types.call op)
  let some key := s.resolve n | throw s!"unresolved framed target '{n}'"
  return ProcInstance.ofCall key (← ts.mapM (parseTy s.params)) (s.params.zip s.inst)

/-- New output places are introduced in the order of their first writes.
    An output loan of a call names the actual at its parent formal. -/
private def declarations (l : Listing) (s : Source) (input : Checked) (origin : String)
    (formals : List Slot) : Result (List Slot) := do
  let mut env := Std.HashMap.ofList (formals.map fun a => (a.name,a))
  let mut locals := #[]
  for (row,pc) in l.code.zipIdx do
    for slot in l.locals.getD pc #[] do
      if env.contains slot.name then throw "shadowed local name"
      env := env.insert slot.name slot
      locals := locals.push slot
    for n in l.words.getD pc #[] do
      if env.contains n then continue
      let slot := {name := n,ty := .word : Slot}
      env := env.insert n slot
      locals := locals.push slot
    let .act op args call_ .. := row | continue
    if call_ then
      let req ← request s op
      let selected ← input.selectMethod req
      let callee := (← input.procedure selected.name).decl
      let actual := (callee.args.map (·.name)).zip args
      for (formal,n) in callee.args.zip args do
        if formal.live || env.contains n then continue
        let ty := formal.ty.subst (callee.params.zip selected.types)
        let roots := formal.origins.map fun roots => roots.map fun r => (actual.lookup r).getD r
        let slot := {name := n,ty,origins := roots : Slot}
        env := env.insert n slot
        locals := locals.push slot
    else
      let dst :: more := args | continue
      if env.contains dst then continue
      if let some source := l.variants[dst]? then
        let some dest := env[source]? | throw "unknown variant destination"
        let slot := {dest with name := dst, live := false}
        env := env.insert dst slot
        locals := locals.push slot
        continue
      let ty ← if op == "borrow.place" || op == "read.place" then do
          let parent :: fields := more | throw "missing projection parent"
          let some root := env[parent]? | throw "unknown projection parent"
          let (_,t) ← FieldProjection.resolve input.records origin root.ty fields
          pure (if op == "borrow.place" then .ref t else t)
        else if ["set","bytes.read"].contains op || (Check.wordBin op).isSome then pure Ty.word
        else continue
      let slot := {name := dst,ty : Slot}
      env := env.insert dst slot
      locals := locals.push slot
  return locals.toList

private def readOp (s : Source) (input : Checked) (named : Selection.Names) (d : Proc)
    (op : String) (args : List String) (call_ : Bool) : Result Op := do
  if call_ then
    let request ← request s op
    let some target := Selection.target (Selection.standalone input) input named request
      | throw s!"unresolved framed instance '{request.spelling}'"
    let actuals ← args.zipIdx.mapM fun (a,i) => Check.callActual d a i
    return .call target [] (actuals.map Prod.fst) (actuals.filterMap Prod.snd)
  -- Decode the operation alone. Its continuations are determined by the
  -- source control structure, including the refusal continuation.
  let words := op :: args ++ ["->","next","next"]
  let labels := Std.HashMap.ofList [("next",1)]
  let .step prim .. ← Check.resolveLine {records := input.records} (.ofProc d) labels 2 0
      {location := "",content := .text words} none | throw "expected a framed primitive"
  return prim

private def refuses : Row → Bool
  | .act _ _ _ .refuse _ | .act _ _ _ _ .refuse => true
  | _ => false

/-- A local view passed to a refusing call ends before an immediate
    refusal return. It is outside the signature and owns no destructor. -/
private def closeReturns (d : Proc) (code : Array Instr) : Array Instr := Id.run do
  let slots := d.slots.toArray
  let mut out := code
  for (ins,pc) in code.zipIdx do
    let .step (.call n ts args windows) yes no := ins | continue
    unless code[no]? matches some (.ret false) do continue
    let loans := args.filter fun i => i ≥ d.args.length && slots[i]?.any (·.ty.isLoan)
    if loans.isEmpty then continue
    out := out.set! pc (.step (.call n ts args windows) yes out.size)
    out := out.push (.step (.endLoans loans) no no)
  return out

/-- Interpret a framed definition in terms of its declared places and
    the selected callees. Neither the output instructions nor the output
    slot indices are consulted to build this program. -/
def control (s : Source) (input : Checked) (named : Selection.Names) (name origin : String) :
    Result (Proc × Array Instr) := do
  let ports ← s.ports
  let l ← read s
  let args := ports.map fun a => ({name := a.name,ty := a.ty,live := a.entry,origins := a.roots} : Slot)
  let locals ← declarations l s input origin args
  let copied := ports.zipIdx.filter (·.1.value)
  let copies ← copied.mapM fun (a,_) => do
    unless a.ty == Ty.word do throw "only word copies are supported in a framed definition"
    pure ({name := "(value copy " ++ a.name ++ ")",ty := a.ty} : Slot)
  let names := fun (f : Port → Bool) => (ports.filter f).map (·.name)
  let d : Proc := {
    name, origin, args, locals := locals ++ copies, params := [],
    yes := names (·.yes), no := names (·.no), labels := [], body := #[],location := origin,
    valueInputs := names (·.value), requiredReadOnly := s.signature.requiredReadOnly}
  let scope := ValueInputs.bodyScope d
  let mut code : Array Instr := #[]
  for ((_,inputPos),i) in copied.zipIdx do
    code := code.push (.step (.set (args.length + locals.length + i) (.reg inputPos)) (i+1) (i+1))
  let refused := l.code.findIdx? (fun r => r matches .ret false)
  for row in l.code do
    let dest := destination l copied.length code.size (refused.getD l.code.size)
    let i ← match row with
      | .ret ok => pure (.ret ok)
      | .fault => pure .fault
      | .jump target => pure (.jump (← dest target))
      | .act n xs call_ y z => do
        let op ← readOp s input named scope n xs call_
        pure (.step op (← dest y) (← dest z))
    code := code.push i
  if refused.isNone && l.code.any refuses then code := code.push (.ret false)
  return (d,closeReturns d code)

structure Certificate (s : Source) (input graph : Checked) (named : Selection.Names) (q : CheckedProc) where
  contract : Contract s q
  proc : CheckedProc
  parsed : control s input named q.decl.name q.decl.origin = .ok (proc.decl,proc.code)
  names : List String
  callees : Link.Valid graph graph id names
  same : Link.Agrees id names proc q

def certify (s : Source) (input graph : Checked) (named : Selection.Names) (q : CheckedProc) :
    Result (Certificate s input graph named q) := do
  let frame ← contract s q
  match h : control s input named q.decl.name q.decl.origin with
  | .error e => throw e
  | .ok (d,code) =>
    let proc := Selection.physical d code q.cleanup q.occupancy
    let context ← Link.certify graph graph id q.decl.name
    if compared : code = proc.code ∧ Link.Agrees id context.names proc q then
      return ⟨frame,proc,by rw [←compared.1]; exact h,context.names,context.valid,compared.2⟩
    else throw "framed instructions, edges, or transfer positions differ from checked Core"

open Reference.Machine in
/-- All fuel lengths and outcomes, including loops, refusal and fault
    unwind. Calls in the source frame execute the actual selected workers. -/
theorem Certificate.run (cert : Certificate s input graph named q) :
    control s input named q.decl.name q.decl.origin = .ok (cert.proc.decl,cert.proc.code) ∧
    Link.observation (exec graph policy fuel (frame cert.proc args) [] m) =
      Link.observation (exec graph policy fuel (frame q args) [] m) := by
  refine ⟨cert.parsed,Link.execution cert.callees ?_ .empty fuel⟩
  unfold frame
  rw [Link.entrySlots_eq cert.same.2.2.2.1 args]
  exact .here cert.same

end Vive.Compiler.Correspondence.Frame
