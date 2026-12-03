-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Scope.References

/-! Read explicitly terminating statements and their physical labels.
    An infinite loop gives its continue target to every nested compound.
    In an ordered motion region, an automatic object has a distinct
    cell, with its initializer executed at the declaration. Name lookup
    inside the region observes declaration order and the closing brace. -/
namespace Vive.C.Scalar.Parser

private structure Context where
  visible : Option (List String) := none
  continueAt : Option String := none
  region : Option String := none

private def base : Place → String
  | .name s => s
  | .field x _ | .deref x => base x

private def declared (names : List String) : Object → Bool
  | .outer p => names.contains (base p)
  | .temp _ => true

private def bound (names : List String) : Block → Bool
  | .ret _ => true
  | .call c => c.args.all fun arg => names.contains (base arg.place)
  | .transfer f => f.body.all fun a => (Scoped.involved a).all (declared names)

private def block (ctx : Context) : Tokens → Option (Block × Tokens)
  | .name "continue" :: .symbol ";" :: rest => do
    return (.transfer ⟨[],[],← ctx.continueAt⟩,rest)
  | .name "return" :: .name "true" :: .symbol ";" :: rest => some (.ret true,rest)
  | .name "return" :: .name "false" :: .symbol ";" :: rest => some (.ret false,rest)
  | rest => do
    if let some (site,tail) := invocation rest then return (.call site,tail)
    let (f,tail) ← fragment rest
    return (.transfer f,tail)

private def statement (ctx : Context) (ts : Tokens) : Option (Block × Tokens) := do
  let (b,tail) ← block ctx ts
  if let some names := ctx.visible then guard (bound names b)
  return (b,tail)

private def loopHeader? : Tokens → Option Tokens
  | .name "for" :: .symbol "(" :: .symbol ";" :: .symbol ";" :: .symbol ")" :: .symbol "{" :: ts => some ts
  | _ => none

private structure Initial where
  locals : List Variable
  values : List Action
  names : List String
  label : String
  rest : Tokens

private def initial : Nat → List String → Tokens → Option Initial
  | k+1,names,.name "uint64_t" :: .name key :: .symbol "=" :: tail => do
    guard (Lexer.identifier key)
    let (val,.symbol ";" :: rest) ← expression {} tail | none
    guard ((Scoped.references val).all (declared names))
    let more ← initial k (key :: names) rest
    return {more with
      locals := ⟨.u64,key,false⟩ :: more.locals
      values := .assign (.outer (.name key)) val :: more.values}
  | _,names,ts => do
    let (label,rest) ← jump ts
    return ⟨[],[],names,label,rest⟩

private structure Point where
  body : Block
  rest : Tokens
  current : Context
  enclosing : List Context
  locals : List Variable := []

private def afterNull : Tokens → Tokens
  | .symbol ";" :: ts => ts
  | ts => ts

private def point (ctx : Context) (enclosing : List Context) (label : String) (ts : Tokens) : Option Point := do
  if ctx.visible.isSome then
    if let [name,_] := label.splitOn "_motion_" then guard (ctx.region == some name)
  if let some tail := loopHeader? (afterNull ts) then
    let ctx' := {ctx with continueAt := some label, region := none}
    let (b,rs) ← statement ctx' tail
    return ⟨b,rs,ctx',ctx :: enclosing,[]⟩
  if let some stem := ctx.region then
    if label == stem ++ "_motion_init" then
      let .symbol ";" :: rs := ts | none
      let i ← initial rs.length (← ctx.visible) rs
      return ⟨.transfer ⟨[],i.values,i.label⟩,i.rest,{ctx with visible := some i.names},enclosing,i.locals⟩
    if label == stem ++ "_motion_advance" then
      let (b,rs) ← statement ctx (afterNull ts)
      return ⟨b,rs,ctx,enclosing,[]⟩
  if let some (b,rs) := statement ctx ts then return ⟨b,rs,ctx,enclosing,[]⟩
  guard (ctx.visible.isSome && label.endsWith "_entry")
  let .symbol "{" :: rs := ts | none
  let stem := label.dropRight "_entry".length
  let (b,rs) ← statement ctx rs
  return ⟨b,rs,{ctx with region := some stem},ctx :: enclosing,[]⟩

abbrev Contents (B V : Type) := List V × List (String × B)

private def flow : Nat → Context → List Context → Tokens → Option (Contents Block Variable)
  | _,_,[],[.symbol "}"] => some ([],[])
  | k+1,_,ctx :: outer,.symbol "}" :: rest => flow k ctx outer rest
  | k+1,ctx,stack,.name label :: .symbol ":" :: after => do
    guard (Lexer.identifier label)
    let p ← point ctx stack label after
    let (vars,blocks) ← flow k p.current p.enclosing p.rest
    return (p.locals ++ vars,(label,p.body) :: blocks)
  | k+1,ctx,stack,ts => do
    let (_,ts) ← statement ctx ts
    flow k ctx stack ts
  | 0,_,_,_ => none

def physicalBody (vars : List Variable) (ts : Tokens) : Option (Contents Block Variable) :=
  let regions := ts.any fun t => match t with | .name s => s.startsWith "L" && s.endsWith "_motion_init" | _ => false
  flow ts.length {visible := if regions then some (vars.map Variable.name) else none} [] ts

end Vive.C.Scalar.Parser
