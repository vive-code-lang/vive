-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Arithmetic
import Vive.Compiler.Correspondence.Sound
import Vive.Compiler.Correspondence.Link
import Vive.Surface.Lanes
import Vive.Surface.Lowering.Emit
import Vive.Surface.Frame.Family

/-! A second interpretation of resolved Surface expressions. It reads the
    syntax tree, never the lowering plan or the expression constant cache. -/
namespace Vive.Compiler.Correspondence.Expression
open Core Reference

structure Source where
  types : Surface.TypeEnv
  fn : Surface.CheckedFunction
  names : Std.HashMap String String
  frame? : Option Vive.Source.Signature := none
  wrapping : Bool := false
  templates : Std.HashMap String Surface.TemplateOrigin := {}
  layouts : Std.HashMap String Surface.ProcedureLayout := {}
  providers : Std.HashMap String Surface.Provider.CallPlan := {}
  operands : Surface.SiteMap (Array (Option Surface.Ownership.OperandTemp)) := {}
  resolve : String → Option String := some
  adapter? : Option Nat := none
  expansion : Option Surface.Frame.Expansion := none

private def fullWord (types : Surface.TypeEnv) (t : Surface.Ty) :=
  (types.domain t).any fun d => d.lower == 0 && d.upper == 2^64 - 1

private def unsigned (types : Surface.TypeEnv) (t : Surface.Ty) :=
  (types.domain t).any fun d => 0 ≤ d.lower && d.lower ≤ d.upper && d.upper < 2^64

private def argument (types : Surface.TypeEnv) (t : Surface.Ty) : Result Link.Place := do
  let ty ← match t with
    | .view .bytes => pure Ty.bytes
    | .view .mutableBytes => pure Ty.mutbytes
    | t => if unsigned types t then pure Ty.word else throw s!"unsupported expression input {t.spelling}"
  return ⟨ty,true,true,true,ty == .word,none,none,none⟩

def formals (c : Source) : Result (List Link.Place) := do
  unless unsigned c.types c.fn.result do throw "expected an unsigned word result"
  let args ← c.fn.params.toList.zipIdx.mapM fun ((_,ty),i) => do
    let a ← argument c.types ty
    return {a with byValue := c.frame?.elim a.byValue fun f => f.formals[i]?.any (·.byValue)}
  return args ++ [⟨.word,false,true,false,false,none,none,none⟩]

structure State where
  vars : Std.HashMap String Symbol
  actions : Array Action := #[]

abbrev Build := StateT State (Except String)

def name (n : String) : Build Symbol := do
  let some s := (← get).vars[n]? | throw s!"unknown expression input '{n}'"
  return s

private def push (a : Action) : Build Nat := do
  let t := (← get).actions.size + 1
  modify fun st => {st with actions := st.actions.push a}
  return t

/-- Narrow unsigned inputs and explicit conversions enforce their nominal
    bounds. An omitted dynamic check needs a separate bounds proof. -/
def rangeCheck (types : Surface.TypeEnv) (ty : Surface.Ty) (x : Symbol) : Build Unit := do
  let some domain := types.domain ty | return
  if domain.lower > 0 then discard <| push (.test .le (.word domain.lower.toNat.toUInt64) x)
  if domain.upper < 2^64-1 then discard <| push (.test .le x (.word domain.upper.toNat.toUInt64))

def binary (framed wrapping : Bool) (token : String) (a b : Symbol) : Build Symbol := do
  if token == "/" || token == "%" then
    return .value (← push (.divide a b)) (if token == "/" then 0 else 1)
  let bitwise : Option IR.Bin := match token with
    | "&" => some .band | "|" => some .bor | "^" => some .xor
    | "<<" | "<<%" => some .shl | ">>" | ">>%" => some .shr
    | _ => none
  if let some op := bitwise then
    if !wrapping && (token == "<<" || token == ">>") then
      let small : Bool := match b with | .word count => count < 64 | _ => false
      unless small do discard <| push (.test .le b (.word 63))
      if token == "<<" then
        let limit ← push (.binary .shr (.word (UInt64.ofNat (2^64-1))) b)
        discard <| push (.test .le a (.value limit 0))
    return .value (← push (.binary op a b)) 0
  let (op,wrap) ← match token with
    | "+" => pure (Arithmetic.add, wrapping) | "+%" => pure (Arithmetic.add, true)
    | "-" => pure (Arithmetic.sub, wrapping) | "-%" => pure (Arithmetic.sub, true)
    | "*" => pure (Arithmetic.mul, wrapping) | "*%" => pure (Arithmetic.mul, true)
    | _ => throw s!"unsupported word operator '{token}'"
  let t := (← get).actions.size + 1
  let body := if framed && !wrap && op == Arithmetic.mul then Arithmetic.frameProduct a b t
    else op.stages wrap a b t
  modify fun st => {st with actions := st.actions ++ body.actions.toArray}
  return body.result

def operationMeaning (token : String) (wrapping : Bool) (a b : Symbol) (framed := true) : Result Meaning := do
  let (answer,state) ← (binary framed wrapping token a b).run {vars := {}}
  return ⟨state.actions.toList,answer⟩

private def applyCall (c : Source) (n : String) (args : Array Surface.Expr)
    (values : List Symbol) : Build Symbol := do
  let some sig := c.types.signatures[n]? | throw s!"unknown expression callee '{n}'"
  let some target := c.names[n]? | throw s!"no unambiguous concrete target for '{n}'"
  unless fullWord c.types sig.result do throw s!"callee '{n}' has a non-word result"
  let t ← push (.call target (values ++ [.vacant]))
  for ((_,ty),i) in sig.params.zipIdx do
    if ty matches .view .bytes | .view .mutableBytes then
      let .name v := args[i]! | throw "expected a named byte view"
      modify fun st => {st with vars := st.vars.insert v.text (.value t i)}
    else unless fullWord c.types ty do throw s!"unsupported argument of '{n}'"
  return .value t args.size

/-- A brace expression records the resolved builtin at its site. A
    logical word frame uses its callable names to distinguish a local
    procedure from a primitive with the same spelling. -/
def Source.packed? (c : Source) (token : Surface.Token) : Option IR.LaneOp :=
  match (c.fn.exprs[token.toSite.key]?).bind (·.call) with
  | some .lanes => Surface.Lanes.parse? token
  | none => if c.frame?.isSome && !c.names.contains token.text then Surface.Lanes.parse? token else none
  | _ => none

def packed (op : IR.LaneOp) (values : List Symbol) : Build Symbol := do
  let args ← op.arguments values (.word 0) fun
    | .word bits => IR.LaneWidth.ofBits? bits.toNat
    | _ => none
  return .value (← push (.binary (.lanes op args.width) args.left args.right)) 0

def invoke (c : Source) (token : Surface.Token) (args : Array Surface.Expr)
    (values : List Symbol) : Build Symbol := do
  if let some op := c.packed? token then return ← packed op values
  if unsigned c.types (.named token.text) then
    let [v] := values | throw "conversion expects one expression"
    rangeCheck c.types (.named token.text) v
    return v
  let target := match (c.fn.exprs[token.toSite.key]?).bind (·.call) with
    | some (.procedure n) => n
    | _ => token.text
  applyCall c target args values

def expr (c : Source) (e : Surface.Expr) : Build Symbol := do
  match e with
  | .name n => name n.text
  | .literal _ w =>
    if w < 2^64 then return .word w.toUInt64
    else throw "word literal out of range"
  | .unary op a =>
    if op.text == "~" then
      unless c.frame?.isSome || fullWord c.types (c.fn.info e).type do throw "arithmetic requires a full unsigned word"
      binary c.frame?.isSome c.wrapping "^" (← expr c a) (.word (-1))
    else
      unless op.text == "-" do throw "unsupported unary word operator"
      binary c.frame?.isSome c.wrapping op.text (.word 0) (← expr c a)
  | .binary op a b =>
    unless c.frame?.isSome || fullWord c.types (c.fn.info e).type do throw "arithmetic requires a full unsigned word"
    let x ← expr c a
    let y ← expr c b
    binary c.frame?.isSome c.wrapping op.text x y
  | .propagate _ (.index (.name v) site index) | .index (.name v) site index =>
    let i ← expr c index
    let word := Symbol.value (← push (.load (← name v.text) i)) 0
    if let some ty := (c.fn.exprs[site.key]?).bind Surface.ExprInfo.conversion? then
      unless unsigned c.types ty do throw "expected an unsigned word conversion"
      rangeCheck c.types ty word
    return word
  | .propagate _ (.call token args) | .call token args =>
    let mut values := []
    for arg in args do
      values := (← expr c arg) :: values
    invoke c token args values.reverse
  | _ => throw s!"unsupported expression at line {e.site.line}"
termination_by sizeOf e

def statements (c : Source) : List Surface.Stmt → Build Symbol
  | [] => throw "missing result"
  | [.ret _ (some e)] => expr c e
  | .store n index value :: more => do
    let i ← expr c index
    let x ← expr c value
    discard <| push (.store (← name n.text) i x)
    statements c more
  | .bind n _ e :: more | .assign n e :: more => do
    let x ← expr c e
    modify fun st => {st with vars := st.vars.insert n.text x}
    statements c more
  | s :: _ => throw s!"unsupported statement at line {s.site.line}"

def meaning (c : Source) : Result Meaning := do
  let .function {body := .statements seq,..} := c.fn.decl.value
    | throw "requires a Surface expression body"
  let vars := Std.HashMap.ofList (c.fn.params.toList.zipIdx.map fun ((n,_),i) => (n,Symbol.value 0 i))
  let run : Build Symbol := do
    for ((_,ty),i) in c.fn.params.zipIdx do rangeCheck c.types ty (.value 0 i)
    statements c seq.toList
  let (answer,state) ← run.run {vars}
  return ⟨state.actions.toList,answer⟩

structure Certificate (c : Source) (q : CheckedProc) where
  body : Meaning
  authored : meaning c = .ok body
  frame : formals c = .ok ((Link.places q.decl).take q.decl.args.length)
  vacant : VacantLocals q q.decl.locals.length
  trace : Derivation q.code c.fn.params.size 0 1 (Shape.initial c.fn.params.size q.decl.locals.length) body

def certify (c : Source) (q : CheckedProc) : Result (Certificate c q) := do
  if c.adapter?.isSome then throw "generated worker requires a command interpretation"
  let n := c.fn.params.size
  match fm : formals c with
  | .error e => throw e
  | .ok args =>
    if same : args = (Link.places q.decl).take q.decl.args.length then
      if live : VacantLocals q q.decl.locals.length then
        match spec : meaning c with
        | .error e => throw e
        | .ok body =>
          let trace ← derive q.code n q.code.size 0 1 (Shape.initial n q.decl.locals.length)
          if agrees : trace.val = body then return ⟨body,spec,by rwa [same] at fm,live,agrees ▸ trace.property⟩
          else throw "lowered operands, effects, guards or result differ from the source expressions"
      else throw "expression frame has initialized local byte views"
    else throw "parameter modes or result ownership differ from the source signature"

theorem Certificate.run (cert : Certificate c q)
    (count : args.size = c.fn.params.size+1) (fresh : args[c.fn.params.size]? = some none)
    (actual : Machine.exec p policy fuel (Machine.frame q args) [] initial =
      .ok (.returned ok slots,final)) :
    meaning c = .ok cert.body ∧
      Evaluation p policy cert.body.result cert.body.actions #[args] initial ok
        (if ok then slots[c.fn.params.size]! else none) final :=
  ⟨cert.authored,cert.trace.sound rfl (Models.entry cert.vacant count fresh) (Run.of_exec actual)⟩

end Vive.Compiler.Correspondence.Expression
