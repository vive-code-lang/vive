-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Arithmetic
import Vive.Compiler.Correspondence.Sound
import Vive.Compiler.Correspondence.Link
import Vive.Surface.Types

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

private def fullWord (types : Surface.TypeEnv) (t : Surface.Ty) :=
  (types.domain t).any fun d => d.lower == 0 && d.upper == 2^64 - 1

private def argument (types : Surface.TypeEnv) (t : Surface.Ty) : Result Link.Place := do
  let ty ← match t with
    | .view .bytes => pure Ty.bytes
    | .view .mutableBytes => pure Ty.mutbytes
    | t => if fullWord types t then pure Ty.word else throw s!"unsupported expression input {t.spelling}"
  return ⟨ty,true,true,true,ty == .word,none,none,none⟩

def formals (c : Source) : Result (List Link.Place) := do
  unless fullWord c.types c.fn.result do throw "expression result is not a full unsigned word"
  let args ← c.fn.params.toList.zipIdx.mapM fun ((_,ty),i) => do
    let a ← argument c.types ty
    return {a with byValue := c.frame?.elim a.byValue fun f => f.formals[i]?.any (·.byValue)}
  return args ++ [⟨.word,false,true,false,false,none,none,none⟩]

private structure State where
  vars : Std.HashMap String Symbol
  actions : Array Action := #[]

private abbrev Build := StateT State (Except String)

private def name (n : String) : Build Symbol := do
  let some s := (← get).vars[n]? | throw s!"unknown expression input '{n}'"
  return s

private def push (a : Action) : Build Nat := do
  let t := (← get).actions.size + 1
  modify fun st => {st with actions := st.actions.push a}
  return t

private def binary (c : Source) (token : String) (a b : Symbol) : Build Symbol := do
  let op ← match token with
    | "+" | "+%" => pure Arithmetic.add
    | "-" | "-%" => pure Arithmetic.sub
    | "*" | "*%" => pure Arithmetic.mul
    | _ => throw s!"unsupported word operator '{token}'"
  let t := (← get).actions.size + 1
  let body := if c.frame?.isSome && !c.wrapping && token == "*" then Arithmetic.frameProduct a b t
    else op.stages (c.wrapping || token.endsWith "%") a b t
  modify fun st => {st with actions := st.actions ++ body.actions.toArray}
  return body.result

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

private def expr (c : Source) (e : Surface.Expr) : Build Symbol := do
  match e with
  | .name n => name n.text
  | .literal _ w =>
    if w < 2^64 then return .word w.toUInt64
    else throw "word literal out of range"
  | .binary op a b =>
    unless c.frame?.isSome || fullWord c.types (c.fn.info e).type do throw "arithmetic requires a full unsigned word"
    let x ← expr c a
    let y ← expr c b
    binary c op.text x y
  | .index (.name v) _ index =>
    let i ← expr c index
    return .value (← push (.load (← name v.text) i)) 0
  | .propagate _ (.call token args) | .call token args =>
    let mut values := []
    for arg in args do
      values := (← expr c arg) :: values
    if fullWord c.types (.named token.text) then
      let [v] := values | throw "conversion expects one expression"
      return v
    applyCall c token.text args values.reverse
  | _ => throw s!"unsupported expression at line {e.site.line}"
termination_by sizeOf e

private def statements (c : Source) : List Surface.Stmt → Build Symbol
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
  let (answer,state) ← (statements c seq.toList).run {vars}
  return ⟨state.actions.toList,answer⟩

structure Certificate (c : Source) (q : CheckedProc) where
  body : Meaning
  authored : meaning c = .ok body
  frame : formals c = .ok ((Link.places q.decl).take q.decl.args.length)
  vacant : VacantLocals q q.decl.locals.length
  trace : Derivation q.code c.fn.params.size 0 1 (Shape.initial c.fn.params.size q.decl.locals.length) body

def certify (c : Source) (q : CheckedProc) : Result (Certificate c q) := do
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
      Evaluation p policy cert.body.result cert.body.actions #[args] initial ok slots[c.fn.params.size]! final :=
  ⟨cert.authored,cert.trace.sound rfl (Models.entry cert.vacant count fresh) (Run.of_exec actual)⟩

end Vive.Compiler.Correspondence.Expression
