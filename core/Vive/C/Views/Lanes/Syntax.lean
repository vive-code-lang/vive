-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Lanes.Window

/-! A speculative byte scan reads every lane of a full group before
    testing the combined predicate. A failed group breaks before
    updating the ordinary result and cursor. -/
namespace Vive.C.Views.Lanes
open Scalar (Place Expr Tokens)
open Scalar.Header (consume)
open Scalar.Parser (expression)

structure Plan where
  range : Window
  width : Nat
  last : Place
  tests : List Expr
  fallback : String
  deriving Repr, DecidableEq

private def literal (n : Nat) : Tokens → Option Tokens
  | .number k :: rest => if k = n then some rest else none
  | _ => none

private def ident (name : String) : Tokens → Option Tokens
  | .name s :: tail => if name = s then some tail else none
  | _ => none

private def width (ts : Tokens) : Option (Nat × Tokens) := do
  let .number w :: ts ← consume "if (lane_count >=" ts | none
  guard (0 < w && w < 2^31)
  let ts ← literal w (← consume ") { while (lane_count >=" ts)
  return (w,← consume ") { uint8_t lane_ok = 1;" ts)

private def store : Tokens → Option (String × Tokens)
  | .name "uint64_t" :: .name id :: ts => do
    guard (Scalar.Lexer.identifier id && id.startsWith "last")
    return (id,← consume "= 0;" ts)
  | _ => none

private def head (w : Nat) (ts : Tokens) : Option Tokens := do
  let after_ ← literal w (← consume "for (uint64_t lane = 0; lane <" ts)
  consume "; ++lane) {" after_

private def load (r : Window) (ts : Tokens) : Option Tokens := do
  let .name id :: rest ← consume "const uint8_t lv0 = (uint64_t)" ts | none
  let (index,tail) ← expression {} (← consume ".data[" rest)
  guard (r.source == .name id && index == .binary .add (word r.cursor) (word (.name "lane")))
  consume "];" tail

private def trials : Nat → Tokens → Option (List Expr × Tokens)
  | n+1,.name "lane_ok" :: .symbol "&=" :: ts => do
    let (e,.symbol ";" :: next) ← expression {} ts | none
    let (more,tail) ← trials n next
    return (e :: more,tail)
  | _,ts => some ([],ts)

private def result (key : String) (ts : Tokens) : Option (Place × Tokens) := do
  let next ← consume "= lv0; } if (!lane_ok) break;" (← ident key ts)
  let (.load (.outer p),.symbol "=" :: rest) ← expression {} next | none
  return (p,← consume ";" (← ident key rest))

private def advance (r : Window) (w : Nat) (ts : Tokens) : Option Tokens := do
  let (.load (.outer cursor),.symbol "+=" :: rest) ← expression {} ts | none
  guard (cursor == r.cursor)
  let rest ← literal w (← consume "; lane_count -=" (← literal w rest))
  r.after (← consume "; } }" rest)

private def protectedNames (last : String) := ["lane_count","capacity","available","lane","lane_ok","lv0",last]

private def distinct (ids : List String) : Place → Bool
  | .name id | .deref (.name id) => !ids.contains id
  | _ => false

def read (ts : Tokens) : Option (Plan × Tokens) := do
  let (r,ts) ← window ts
  let (size,ts) ← width ts
  let (local_,ts) ← store ts
  let ts ← load r (← head size ts)
  let (checks,ts) ← trials ts.length ts
  let (dst,ts) ← result local_ ts
  let names := protectedNames local_
  guard ([r.source,r.cursor,dst].all (distinct names))
  if let .arg limit := r.limit then guard (distinct names limit)
  let ts ← advance r size ts
  let .name fallback :: .symbol ":" :: _ := ts | none
  return (⟨r,size,dst,checks,fallback⟩,ts)

end Vive.C.Views.Lanes
