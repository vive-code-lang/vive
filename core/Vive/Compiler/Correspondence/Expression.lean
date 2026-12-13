-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Tables
import Vive.Core.IR.Lanes.Syntax
import Vive.Compiler.Correspondence.Arithmetic
import Vive.Compiler.Correspondence.Sound
import Vive.Compiler.Correspondence.Link.Frame
import Vive.Compiler.Correspondence.Expression.Source

/-! A second interpretation of resolved Surface expressions. It reads the
    syntax tree, never the lowering plan or the expression constant cache. -/
namespace Vive.Compiler.Correspondence.Expression
open Core Reference

def formals (c : Source) : List Link.Place :=
  c.params.toList.map Prod.snd ++ [⟨.word,false,true,false,false,none,none,none⟩]

def packed (op : IR.LaneOp) (values : List Symbol) : Build Symbol := do
  let args ← op.arguments values (.word 0) fun
    | .word bits => IR.LaneWidth.ofBits? bits.toNat
    | _ => none
  return .value (← push (.binary (.lanes op args.width) args.left args.right)) 0

def invoke (c : Source) (token : Surface.Token) (args : Array Surface.Expr)
    (values : List Symbol) : Build Symbol := do
  if let some op := c.packed? token then return ← packed op values
  let some (target,types) := c.names[token.text]? | throw s!"unknown expression callee '{token.text}'"
  let t ← push (.call target (values ++ [.vacant]))
  for (ty,i) in types.zipIdx do
    if ty matches .bytes | .mutbytes then
      let .name v := args[i]! | throw "expected a named byte view"
      modify fun st => {st with vars := st.vars.insert v.text (.value t i)}
  return .value t args.size

def expr (c : Source) (e : Surface.Expr) : Build Symbol := do
  match e with
  | .name n => name n.text
  | .literal _ w =>
    if w < 2^64 then return .word w.toUInt64
    else throw "word literal out of range"
  | .unary op a =>
    if op.text == "~" then
      binary true c.wrapping "^" (← expr c a) (.word (-1))
    else
      unless op.text == "-" do throw "unsupported unary word operator"
      binary true c.wrapping op.text (.word 0) (← expr c a)
  | .binary op a b =>
    let x ← expr c a
    let y ← expr c b
    binary true c.wrapping op.text x y
  | .propagate _ (.index (.name v) _ index) | .index (.name v) _ index =>
    let i ← expr c index
    return .value (← push (.load (← name v.text) i)) 0
  | .propagate _ (.call token args) | .call token args =>
    let mut values := []
    for arg in args do
      values := (← expr c arg) :: values
    invoke c token args values.reverse
  | _ => throw s!"unsupported expression at line {e.site.line}"
termination_by sizeOf e

def statements (c : Source) : List Framed.Statement → Build Symbol
  | [] => throw "missing result"
  | [.returnValues true [e]] => expr c e
  | .write (.index (.name n) _ index) value none :: more => do
    let i ← expr c index
    let x ← expr c value
    discard <| push (.store (← name n.text) i x)
    statements c more
  | .assign n _ e :: more => do
    let x ← expr c e
    modify fun st => {st with vars := st.vars.insert n.text x}
    statements c more
  | _ => throw "unsupported expression statement"

def meaning (c : Source) : Result Meaning := do
  let vars := Analysis.Indexed.toMap c.params.toList fun i (n,_) => (n,Symbol.value 0 i)
  let (answer,state) ← (statements c c.body).run {vars}
  return ⟨state.actions.toList,answer⟩

structure Certificate (c : Source) (q : CheckedProc) where
  body : Meaning
  authored : meaning c = .ok body
  frame : formals c = (Link.places q.decl).take q.decl.args.length
  vacant : VacantLocals q q.decl.locals.length
  trace : Derivation q.code c.params.size 0 1 (Shape.initial c.params.size q.decl.locals.length) body

def certify (c : Source) (q : CheckedProc) : Result (Certificate c q) := do
  let n := c.params.size
  if same : formals c = (Link.places q.decl).take q.decl.args.length then
    if live : VacantLocals q q.decl.locals.length then
      match spec : meaning c with
      | .error e => throw e
      | .ok body =>
        let trace ← derive q.code n q.code.size 0 1 (Shape.initial n q.decl.locals.length)
        if agrees : trace.val = body then return ⟨body,spec,same,live,agrees ▸ trace.property⟩
        else throw "lowered operands, effects, guards or result differ from the source expressions"
    else throw "expression frame has initialized local byte views"
  else throw "parameter modes or result ownership differ from the source signature"

theorem Certificate.run (cert : Certificate c q)
    (count : args.size = c.params.size+1) (fresh : args[c.params.size]? = some none)
    (actual : Machine.exec p policy fuel (Machine.frame q args) [] initial =
      .ok (.returned ok slots,final)) :
    meaning c = .ok cert.body ∧
      Evaluation p policy cert.body.result cert.body.actions #[args] initial ok
        (if ok then slots[c.params.size]! else none) final :=
  ⟨cert.authored,cert.trace.sound rfl (Models.entry cert.vacant count fresh) (Run.of_exec actual)⟩

end Vive.Compiler.Correspondence.Expression
