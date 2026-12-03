-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Operands

/-! A logical call separates evaluation of its live inputs from binding
    its destinations. An edit or a transfer names storage. A plain
    scalar expression denotes its value when that operand is reached. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token)
open Surface.Frame (Callable)

structure Callee where
  target : Token
  signature : Callable
  receiver : Option String := none

private def member? (ctx : Context) (t : Token) : Read (Option Callee) := do
  if ctx.source.body.logical.isNone then return none
  let [key, method] := t.text.splitOn "." | return none
  let some ty ← typeOf key | return none
  let app ← liftM (Core.typeApplication (ty.splitOn "@").head!)
  let choices ← match app with
    | ("ref", [p]) => do pure [app, ← liftM (Core.typeApplication p)]
    | _ => pure [app]
  for (record, params) in choices do
    let member := resolveTarget ctx (record ++ "_" ++ method)
    let target := if params.isEmpty then member else member ++ "<" ++ ",".intercalate params ++ ">"
    if let some signature ← liftM (ctx.calls.lookup target) then
      return some ⟨{t with text := target}, signature, some key⟩
  return none

def callee? (t : Token) : Read (Option Callee) := do
  let ctx ← read
  if let some member ← member? ctx t then return some member
  let name := resolveTarget ctx t.text
  let signature ← liftM (ctx.calls.lookup name)
  return signature.map fun c => ⟨{t with text := name}, c, none⟩

structure Input where
  term : Expr
  eval : Option String → Read String
  produce? : Option (Option String → Read String) := none

private def Input.named (t : Token) (key mode : String) : Input :=
  let ref := Expr.name {t with text := key}
  {term := if mode.isEmpty then ref else .unary {t with text := mode} ref,
   eval := fun out => do put t.toSite out (← name key)}

def Input.spelling (arg : Input) :=
  match arg.term with
  | .name n => n.text
  | _ => ""

def Callee.formals (c : Callee) : List Input :=
  c.signature.inputs.map fun f => Input.named c.target f.name (c.signature.mode f).argument

def Callee.supplied (c : Callee) (given : List Input) :=
  match c.receiver with
  | none => given
  | some n => Input.named c.target n "" :: given

def Callee.arguments (c : Callee) (given : List Input) :=
  forwarded (c.supplied given) c.formals Input.spelling

/-- A field receiver occupies the first position. An omitted range
    takes its names and modes from consecutive live formals. -/
theorem Callee.arguments_iff (c : Callee) :
    c.arguments given = .ok args ↔ Forward Input.spelling (c.supplied given) c.formals args :=
  forwarded_iff

private def pass (term : Input) (ty : String) : Read String := do
  if ty == "word" then return ← boolWord term.term.site (← term.eval none)
  if decimals term.term && (← floating ty) then return ← term.eval (some (← temporary ty))
  if !(term.term matches .name _) && (ty == "bool" || (← fixed ty)) then
    return ← term.eval (some (← temporary ty))
  term.eval none

private def argument (c : Callable) (f : Source.Formal) (arg : Input) (later : Bool) :
    Read (String × Option Surface.Frame.ScalarRead) := do
  if let .unary marker e := arg.term then
    if ["edit", "move", "&"].contains marker.text then
      let (base, fields) ← address e
      if marker.text == "&" && fields.isEmpty then
        let ty ← if c.typeParams.isEmpty then pure (f.type.getD "") else borrowType e
        return (← borrow marker.toSite e (some (← temporary ty)), none)
      return (".".intercalate (base :: fields), none)
  let value ← match c.mode f, arg.produce? with
    | .take, some make => make f.type
    | _, _ => pass arg (f.type.getD "word")
  let ty := f.type <|> (← typeOf value)
  let copy := !c.logical && !f.byValue && ty.all (fun t => t.isEmpty || t == "word")
  if copy then
    let start := (← get).program.commands.size
    let dst ← temporary
    effect arg.term.site "set" [dst, value]
    return (dst, some {place := value, saved := dst, start})
  let held ← hold arg.term value later
  return (held.saved, some held)

abbrev Bindings := List (String × String)

/-- Each actual is read before the next operand. Snapshot obligations
    end at the call, after all expression effects and before publication. -/
def Callee.inputs (c : Callee) (given : List Input) : Read Bindings := do
  let args ← liftM (c.arguments given)
  let inputs := c.signature.inputs
  unless inputs.length = args.length do throw s!"input arity of '{c.target.text}'"
  let mut pending := args.countP fun a => mayWrite a.term
  let mut held := #[]
  let mut bindings := #[]
  for (f, arg) in inputs.zip args do
    if mayWrite arg.term then pending := pending - 1
    let (v, seen) ← argument c.signature f arg (pending > 0)
    bindings := bindings.push (f.name, v)
    if let some saved := seen then held := held.push saved
  consumes held.toList
  return bindings.toList

end Vive.Compiler.Correspondence.Framed
