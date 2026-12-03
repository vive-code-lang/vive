-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Guard
import Vive.C.Scalar.Worker.Initializers

/-!
# A guarded counted C loop

Read the scope containing a count local, a short-circuit guard, a
sequence of initialized words, a counted for statement, and its exit
jump. The loop body is a sequence of labeled statements supplied
to the appropriate worker reader. Its final label precedes the
ordered updates and the increment of the loop variable.
-/
namespace Vive.C.Scalar.Ordered

structure Region where
  laps : String
  lap : String
  guard : Guard
  initial : List (Variable × Expr)
  first : String
  body : Tokens
  next : String
  advances : List Action
  exit : String

private def scopeEnd (depth : Nat) (found : Tokens) : Tokens → Option (Tokens × Tokens)
  | [] => none
  | .symbol "{" :: ts => scopeEnd (depth+1) (.symbol "{" :: found) ts
  | .symbol "}" :: ts => if depth == 0 then some (found.reverse,ts) else scopeEnd (depth-1) (.symbol "}" :: found) ts
  | t :: ts => scopeEnd depth (t :: found) ts

private def iterator (laps lap : String) : Tokens → Option (String × Tokens)
  | .name "for" :: .symbol "(" :: .name "uint64_t" :: .name index :: .symbol "=" :: .number 0 :: .symbol ";" ::
      .name cur :: .symbol "<" :: .name limit :: .symbol ";" :: .symbol "++" :: .name updated :: .symbol ")" ::
      .symbol "{" :: ts => do
    guard (index == lap && cur == lap && limit == laps && updated == lap)
    Parser.jump ts
  | _ => none

private def updates (scope : Parser.Scope) (ts : Tokens) : Option (List Action × String) := do
  let (body,.symbol "}" :: tail) ← Parser.increments scope ts.length ts | none
  let (exit,[.symbol "}"]) ← Parser.jump tail | none
  return (body,exit)

private def latch (scope : Parser.Scope) (depth : Nat) (found : Tokens) :
    Tokens → Option (Tokens × String × List Action × String)
  | [] => none
  | .name label :: .symbol ":" :: .symbol ";" :: ts => do
    if depth == 0 && Lexer.identifier label then
      if let some (steps,exit) := updates scope ts then
        return (found.reverse,label,steps,exit)
    latch scope depth (.symbol ";" :: .symbol ":" :: .name label :: found) ts
  | .symbol "{" :: ts => latch scope (depth+1) (.symbol "{" :: found) ts
  | .symbol "}" :: ts => if depth == 0 then none else latch scope (depth-1) (.symbol "}" :: found) ts
  | t :: ts => latch scope depth (t :: found) ts

private def renamed (ts : Tokens) (stem : String) : Option (String × String × Tokens) := do
  if stem.isEmpty then return ("laps","lap",ts)
  let count := stem ++ "_laps"
  let index := stem ++ "_lap"
  guard (!ts.contains (.name count) && !ts.contains (.name index))
  let routed := ts.map fun
    | .name "laps" => .name count
    | .name "lap" => .name index
    | t => t
  return (count,index,routed)

/-- The optional stem disambiguates the two automatic counter
    objects from those in other loop scopes of the same function. -/
def Region.parse (ts : Tokens) (scope : Parser.Scope := {}) (stem := "") : Option (Region × Tokens) := do
  let .symbol "{" :: .name "uint64_t" :: .name "laps" :: .symbol ";" :: .name "if" :: .symbol "(" :: ts := ts | none
  let (ts,tail) ← scopeEnd 0 [] ts
  let (laps,lap,ts) ← renamed ts stem
  let (conditions,.symbol "{" :: ts) ← Guard.parse ts scope laps | none
  let (initial,ts) ← Parser.initializers scope ts.length ts
  let (first,ts) ← iterator laps lap ts
  let (body,next,steps,exit) ← latch scope 0 [] ts
  return (⟨laps,lap,conditions,initial,first,body,next,steps,exit⟩,tail)

def Region.declarations (r : Region) : List Variable :=
  [⟨.u64,r.laps,false⟩] ++ r.initial.map Prod.fst ++ [⟨.u64,r.lap,false⟩]

def counter (name : String) := Object.outer (.name name)

def Region.condition (r : Region) := r.first ++ ".for"

def Region.setup? (r : Region) (fallback : String) : Option Fragment := do
  let steps ← r.guard.actions? (counter r.laps) fallback
  return ⟨[],steps ++ Parser.assignments r.initial ++ [.assign (counter r.lap) (.literal .int 0)],r.condition⟩

def Region.test (r : Region) : Fragment :=
  ⟨[],[.branch (.binary .lt (.load (counter r.lap)) (.load (counter r.laps))) r.first],r.exit⟩

def Region.advance (r : Region) : Fragment :=
  let i := counter r.lap
  ⟨[],r.advances ++ [.assign i (.binary .add (.load i) (.literal .u64 1))],r.condition⟩

end Vive.C.Scalar.Ordered
