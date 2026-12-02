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
  locals : Array Slot := #[]
  code : Array Row := #[]
  deriving Inhabited

private def Listing.add (l : Listing) (r : Row) := {l with code := l.code.push r}
private def Listing.fallsThrough (l : Listing) :=
  !l.code.back?.any (fun r => r matches .jump _ | .ret _ | .fault)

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

private def condition (s : Source) : Parse (Edge → Edge → Row) := do
  if ← accept "try" then
    let (name,args,call_) ← operation s
    return Row.act name args call_
  let a := (← take).text
  let cmp := (← take).text
  let b := (← take).text
  match cmp with
  | "==" => return Row.act "eq" [a,b] false
  | "!=" => return fun y n => .act "eq" [a,b] false n y
  | "<" => return Row.act "lt" [a,b] false
  | ">" => return Row.act "lt" [b,a] false
  | "<=" => return Row.act "le" [a,b] false
  | ">=" => return Row.act "le" [b,a] false
  | _ => throw "unsupported framed condition"

private def assign (dst : String) : Parse Row := do
  let plain := fun op args => Row.act op args false .next .next
  if ← accept "move" then return plain "move" [(← take).text,dst]
  if ← accept "&" then
    let parts := (← Surface.Frame.parseWord [";"]).splitOn "."
    return plain "borrow.place" (dst :: parts)
  let src := (← take).text
  if (← peek).text == ";" then return plain "set" [dst,src]
  let op ← match (← take).text with
    | "+%" => pure "add" | "-%" => pure "sub" | "*%" => pure "mul"
    | "^" => pure "xor" | "&" => pure "and" | "|" => pure "or"
    | _ => throw "unsupported framed assignment"
  return plain op [dst,src,(← take).text]

private def statement (s : Source) (l : Listing) : Parse Listing := do
  let head := (← peek).text
  if (← peekAt 1).text == ":" then
    discard take
    expect ":"
    return {l with labels := l.labels.insert head l.code.size}
  let mut l := l
  if head == "return" || head == "fail" then
    discard take
    if let some exit_ := s.body.logical then
      let ok := head == "return"
      if (← peek).text != ";" then
        let [dst] := if ok then exit_.success else exit_.failure | throw "multiple framed results"
        if (← peek).text == dst && (← peekAt 1).text == ";" then discard take
        else l := l.add (← assign dst)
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
      l := {l with locals := l.locals.push (← s.slot n ty false)}
      if ← accept "=" then l := l.add (← assign n)
      unless ← accept "," do break
  else if head == "goto" then
    discard take
    l := l.add (.jump (.label (← take).text))
  else if head == "guard" then
    discard take
    let branch ← condition s
    l := l.add (branch .next .refuse)
  else if (← peekAt 1).text == "=" then
    discard take
    expect "="
    l := l.add (← assign head)
  else
    let (op,args,call_) ← operation s
    let (yes,no) ← edge
    if op == "fault" && !call_ && args.isEmpty then l := l.add .fault
    else l := l.add (.act op args call_ yes no)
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
    let branch ← condition s
    expect "{"
    let test := l.code.size
    let mut then_ ← block s (l.add .fault) k
    if head == "while" then then_ := then_.add (.jump (.pc test))
    let hasElse ← accept "else"
    let skip := then_.code.size
    let needsJump := hasElse && then_.fallsThrough
    if needsJump then then_ := then_.add .fault
    let other := then_.code.size
    let mut both := then_
    if hasElse then
      expect "{"
      both ← block s both k
    if needsJump then both := {both with code := both.code.set! skip (.jump (.pc both.code.size))}
    let code := both.code.set! test (branch .next (.pc other))
    block s {both with code} k

private def read (s : Source) : Result Listing := do
  let parser : Parse Listing := do
    expect "{"
    let l ← block s {} s.body.tokens.size
    expect "<eof>"
    return if s.body.logical.isSome && l.fallsThrough then l.add (.ret true) else l
  return (← Surface.Pass.finish parser {path := "<frame>",tokens := s.body.tokens}).1

private def destination (l : Listing) (base pc : Nat) : Edge → Result Nat
  | .next => pure (pc+1)
  | .refuse => pure (base+l.code.size)
  | .pc i => pure (base+i)
  | .label n => (l.labels[n]?).elim (.error s!"unknown framed label '{n}'") fun i => pure (base+i)

private def readOp (s : Source) (input : Checked) (named : Selection.Names) (d : Proc)
    (op : String) (args : List String) (call_ : Bool) : Result Op := do
  if call_ then
    let (n,ts) ← nameArg (s.types.call op)
    let some key := s.resolve n | throw s!"unresolved framed target '{n}'"
    let request := ProcInstance.ofCall key (← ts.mapM (parseTy s.params)) (s.params.zip s.inst)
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

/-- Interpret a framed definition in terms of its declared places and
    the selected callees. Neither the output instructions nor the output
    slot indices are consulted to build this program. -/
def control (s : Source) (input : Checked) (named : Selection.Names) (name origin : String) :
    Result (Proc × Array Instr) := do
  let ports ← s.ports
  let l ← read s
  let args := ports.map fun a => ({name := a.name,ty := a.ty,live := a.entry,origins := a.roots} : Slot)
  let copied := ports.zipIdx.filter (·.1.value)
  let copies ← copied.mapM fun (a,_) => do
    unless a.ty == Ty.word do throw "only word copies are supported in a framed definition"
    pure ({name := "(value copy " ++ a.name ++ ")",ty := a.ty} : Slot)
  let names := fun (f : Port → Bool) => (ports.filter f).map (·.name)
  let d : Proc := {
    name, origin, args, locals := l.locals.toList ++ copies, params := [],
    yes := names (·.yes), no := names (·.no), labels := [], body := #[],location := origin,
    valueInputs := names (·.value), requiredReadOnly := s.signature.requiredReadOnly}
  let scope := ValueInputs.bodyScope d
  let mut code : Array Instr := #[]
  for ((_,inputPos),i) in copied.zipIdx do
    code := code.push (.step (.set (args.length + l.locals.size + i) (.reg inputPos)) (i+1) (i+1))
  for row in l.code do
    let dest := destination l copied.length code.size
    let i ← match row with
      | .ret ok => pure (.ret ok)
      | .fault => pure .fault
      | .jump target => pure (.jump (← dest target))
      | .act n xs call_ y z => do
        let op ← readOp s input named scope n xs call_
        pure (.step op (← dest y) (← dest z))
    code := code.push i
  if l.code.any refuses then code := code.push (.ret false)
  return (d,code)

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
