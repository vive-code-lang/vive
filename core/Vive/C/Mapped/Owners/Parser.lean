-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Parser.Expressions

/-! Read allocate/drop calls, subscripts and their optional explicit
bounds guards. The typed owner lvalue resolves through the original
function declaration. -/
namespace Vive.C.Mapped.Owners.Parser

open Body (Vars)
open Body.Parser (place part operand)
open Scalar (Tokens)
open Core.IR (Arg)

private def flavor : String → Option Flavor
  | "vv_owner_new" => some .zeroed
  | "vv_owner_overwrite" => some .overwrite
  | _ => none

private def slot (vs : Vars) (ts : Tokens) : Option (Nat × Tokens) := do
  let (p,tail) ← place ts
  return (← vs.id? p,tail)

private def word (vs : Vars) (ts : Tokens) : Option (Arg × Tokens) := do
  let (expr,ts) ← Scalar.Parser.expression {} ts
  return (← operand vs expr,ts)

private def index (vs : Vars) (ts : Tokens) : Option (Nat × Arg × Tokens) := do
  let (i,.symbol "[" :: ts) ← part vs "data" ts | none
  guard (vs.type? i == some .owner)
  if let some (n,.symbol "]" :: tail) := Vive.C.Owners.Allocation.offset ts then
    return (i,.lit (n.eval (2^64-1)).toUInt64,tail)
  let (a,.symbol "]" :: ts) ← word vs ts | none
  return (i,a,ts)

private def bounds (vs : Vars) (ts : Tokens) : Option (Option (Nat × Arg × String) × Tokens) := do
  let .name "if" :: .symbol "(" :: ts := ts | return (none,ts)
  let (check_,.symbol ")" :: ts) ← Scalar.Parser.expression {} ts | none
  let (idx,size) ← match check_ with
    | .unary .logicalNot (.binary .lt x y) | .binary .ge x y => some (x,y)
    | _ => none
  let .load (.outer (.field p "len")) := size | none
  let (no,ts) ← Scalar.Parser.jump ts
  return (some (← vs.id? p,← operand vs idx,no),ts)

private def destination (v : Nat) (x : Arg) (check_ : Option (Nat × Arg × String)) : Option (Option String) :=
  match check_ with
  | none => some none
  | some (w,y,fail) => if v == w && x == y then some (some fail) else none

private def items (vs : Vars) : Nat → Tokens → Option (List Arg × Tokens)
  | k+1,ts => do
    let (x,ts) ← word vs ts
    match ts with
    | .symbol "}" :: rest => return ([x],rest)
    | .symbol "," :: tail =>
      let (xs,rest) ← items vs k tail
      return (x :: xs,rest)
    | _ => none
  | 0,_ => none

private def initial (vs : Vars) : Tokens → Option (List Arg × Tokens)
  | .name "NULL" :: ts => some ([],ts)
  | ts => do
    let ts ← Scalar.Header.consume "(const uint64_t[]){" ts
    items vs ts.length ts

private def cleared (vs : Vars) (dest : String) (ts : Tokens) : Option (Operation × Tokens) := do
  let idx ← vs.id? (.name dest)
  let (b,rest) ← Vive.C.Owners.Allocation.parsePrefix dest "" ts
  return (.allocate ⟨.overwrite,b.stores⟩ idx (.lit b.words.toUInt64) b.granted b.refused,rest)

private def copied (vs : Vars) (tail : Tokens) : Option (Operation × Tokens) := do
  let (v,.symbol "," :: tail) ← slot vs tail | none
  let (xs,.symbol "," :: .number n :: .symbol ")" :: .symbol ")" :: ts) ← initial vs tail | none
  guard (n = xs.length ∧ n < 2^63)
  let (y,ts) ← Scalar.Parser.jump ts
  let (no,ts) ← Scalar.Parser.jump ts
  return (.fromWords v xs y no,ts)

private def allocate (vs : Vars) (fn : String) (tail : Tokens) : Option (Operation × Tokens) := do
  let kind ← flavor fn
  let (v,.symbol "," :: tail) ← slot vs tail | none
  let (n,.symbol ")" :: .symbol ")" :: tail) ← word vs tail | none
  let (y,ts) ← Scalar.Parser.jump tail
  let (f,ts) ← Scalar.Parser.jump ts
  return (.allocate {flavor := kind} v n y f,ts)

private def drop (vs : Vars) (tail : Tokens) : Option (Operation × Tokens) := do
  let (v,.symbol ")" :: .symbol ";" :: tail) ← slot vs tail | none
  let (next,ts) ← Scalar.Parser.jump tail
  return (.drop v next,ts)

private def access (vs : Vars) (ts : Tokens) : Option (Operation × Tokens) := do
  let (test,ts) ← bounds vs ts
  if let some (v,i,.symbol "=" :: tail) := index vs ts then
    let (x,.symbol ";" :: tail) ← word vs tail | none
    let (next,tail) ← Scalar.Parser.jump tail
    return (.store v i x next (← destination v i test),tail)
  let (d,.symbol "=" :: ts) ← slot vs ts | none
  let (v,i,.symbol ";" :: ts) ← index vs ts | none
  let (next,ts) ← Scalar.Parser.jump ts
  return (.load d v i next (← destination v i test),ts)

private inductive Head where
  | initialize (dest : String)
  | construct (fn : String) (args : Tokens)
  | release (args : Tokens)
  | indexed

private def head : Tokens → Head
  | .name "if" :: .symbol "(" :: .symbol "!" :: .symbol "(" :: .name "vv_owner_overwrite" ::
      .symbol "(" :: .symbol "&" :: .name dest :: _ => .initialize dest
  | .name "if" :: .symbol "(" :: .name fn :: .symbol "(" :: .symbol "&" :: args => .construct fn args
  | .name "vv_owner_drop" :: .symbol "(" :: .symbol "&" :: args => .release args
  | _ => .indexed

def operation (vs : Vars) (ts : Tokens) : Option (Operation × Tokens) :=
  match head ts with
  | .initialize dest => cleared vs dest ts
  | .construct "vv_owner_from" args => copied vs args
  | .construct fn args => allocate vs fn args
  | .release args => drop vs args
  | .indexed => access vs ts

end Vive.C.Mapped.Owners.Parser
