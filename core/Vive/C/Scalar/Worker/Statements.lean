-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Calls
import Vive.C.Scalar.Scope.References
import Vive.C.Scalar.Ordered.Region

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
  | rest => operation rest
where
  operation (rest : Tokens) : Option (Block × Tokens) := do
    if let some (site,tail) := invocation rest then return (.call site,tail)
    let (f,tail) ← fragment rest
    return (.transfer f,tail)

private def statement (ctx : Context) (ts : Tokens) : Option (Block × Tokens) := do
  let (b,tail) ← block ctx ts
  if let some names := ctx.visible then guard (bound names b)
  return (b,tail)

private structure Initial where
  locals : List Variable
  values : List Action
  names : List String
  label : String
  rest : Tokens

private def registered (names : List String) (items : List (Variable × Expr)) : Option (List String) :=
  items.foldlM (fun names (v,e) => do
    guard ((Scoped.references e).all (declared names))
    return v.name :: names) names

private def initial (names : List String) (ts : Tokens) : Option Initial := do
  let (items,ts) ← initializers {} ts.length ts
  let names ← registered names items
  let (label,rest) ← jump ts
  return ⟨items.map Prod.fst,assignments items,names,label,rest⟩

private def advancing (ts : Tokens) : Option (Fragment × Tokens) := do
  let (body,ts) ← increments {} ts.length ts
  let (label,rest) ← jump ts
  return (⟨[],body,label⟩,rest)

private def counted (names : List String) (r : Ordered.Region) : Option Context := do
  guard (!names.contains "lap" && !names.contains "laps")
  let visible := fun ns e => (Scoped.references e).all (declared ns)
  let operands := match r.guard.count with
    | .inline hi lo | .runtime hi lo _ => [hi,lo]
  guard ((r.guard.before ++ operands).all (visible names))
  let names := r.laps :: names
  guard (r.guard.after.all (visible names))
  let names := r.lap :: (← registered names r.initial)
  guard (r.advances.all fun a => (Scoped.involved a).all (declared names))
  return {visible := some names}

private structure Point where
  body : Block
  rest : Tokens
  current : Context
  enclosing : List Context
  locals : List Variable := []

private def afterNull : Tokens → Tokens
  | .symbol ";" :: ts => ts
  | ts => ts

def loopHeader? (tokens : Tokens) : Option Tokens := match afterNull tokens with
  | .name "for" :: .symbol "(" :: .symbol ";" :: .symbol ";" :: .symbol ")" :: .symbol "{" :: ts => some ts
  | _ => none

private def point (ctx : Context) (enclosing : List Context) (label : String) (ts : Tokens) : Option Point := do
  if ctx.visible.isSome then
    if let [name,_] := label.splitOn "_motion_" then guard (ctx.region == some name)
  if let some tail := loopHeader? ts then
    let ctx' := {ctx with continueAt := some label, region := none}
    let (b,rs) ← statement ctx' tail
    return ⟨b,rs,ctx',ctx :: enclosing,[]⟩
  if let some stem := ctx.region then
    if label == stem ++ "_motion_init" then
      let .symbol ";" :: rs := ts | none
      let i ← initial (← ctx.visible) rs
      return ⟨.transfer ⟨[],i.values,i.label⟩,i.rest,{ctx with visible := some i.names},enclosing,i.locals⟩
    if label == stem ++ "_motion_advance" then
      if let some (f,tail) := advancing (afterNull ts) then
        guard (bound (← ctx.visible) (.transfer f))
        return ⟨.transfer f,tail,ctx,enclosing,[]⟩
      let (b,rs) ← statement ctx (afterNull ts)
      return ⟨b,rs,ctx,enclosing,[]⟩
  if let some (b,rs) := statement ctx ts then return ⟨b,rs,ctx,enclosing,[]⟩
  guard (ctx.visible.isSome && label.endsWith "_entry")
  let .symbol "{" :: rs := ts | none
  let stem := label.dropRight "_entry".length
  let (b,rs) ← statement ctx rs
  return ⟨b,rs,{ctx with region := some stem},ctx :: enclosing,[]⟩

abbrev Contents (B V : Type) := List V × List (String × B)

/-- Keep labels in reverse order across scopes so reading the next
    instruction never retains a stack frame for its predecessor. -/
private def flow (vars : List Variable) (rows : List (String × Block)) :
    Nat → Context → List Context → Tokens → Option (Contents Block Variable)
  | _,_,[],[.symbol "}"] => some (vars,rows)
  | k+1,_,ctx :: outer,.symbol "}" :: rest => flow vars rows k ctx outer rest
  | k+1,ctx,stack,.name label :: .symbol ":" :: after => do
    guard (Lexer.identifier label)
    if let some (r,rs) := Ordered.Region.parse after {} label then
      let .name fallback :: .symbol ":" :: _ := rs | none
      let f ← r.setup? fallback
      let inside ← counted (← ctx.visible) r
      let first := (r.condition,Block.transfer r.test)::(label,.transfer f)::rows
      let (vars,body) ← flow (r.declarations.reverse ++ vars) first k inside [] (r.body ++ [.symbol "}"])
      flow vars ((r.next,.transfer r.advance)::body) k ctx stack rs
    else
      let p ← point ctx stack label after
      flow (p.locals.reverse ++ vars) ((label,p.body)::rows) k p.current p.enclosing p.rest
  | k+1,ctx,stack,.symbol "{" :: .name "goto" :: .name dst :: .symbol ";" :: ts => do
    let [stem,_] := dst.splitOn "_motion_first_" | none
    flow vars rows k {ctx with region := some stem} (ctx :: stack) ts
  | k+1,ctx,stack,ts => do
    let (_,ts) ← statement ctx ts
    flow vars rows k ctx stack ts
  | 0,_,_,_ => none

def physicalBody (vars : List Variable) (ts : Tokens) : Option (Contents Block Variable) := do
  let regions := ts.any fun t => match t with | .name s => s.startsWith "L" && (s.endsWith "_motion_init" || s.endsWith "_next") | _ => false
  let (decls,rows) ← flow [] [] ts.length {visible := if regions then some (vars.map Variable.name) else none} [] ts
  return (decls.reverse,rows.reverse)

end Vive.C.Scalar.Parser
