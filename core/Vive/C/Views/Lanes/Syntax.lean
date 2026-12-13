-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Lanes.Reduction

/-! Read the physical batch, its optional inclusion predicates,
    and an optional reduction with a local partial result. -/
namespace Vive.C.Views.Lanes
open Scalar (Place Expr Tokens)
open Scalar.Header (consume)
open Scalar.Parser (expression)

structure Lap where
  last : Place
  tests : List Expr
  method : Method
  target : Option Place
  deriving Repr, DecidableEq

structure Plan extends Lap where
  range : Window
  batches : List Batch
  fallback : String
  deriving Repr, DecidableEq

private def literal (n : Nat) : Tokens → Option Tokens
  | .number k :: rest => if k = n then some rest else none
  | _ => none

private def ident (name : String) : Tokens → Option Tokens
  | .name s :: tail => if name = s then some tail else none
  | _ => none

private def width (ts : Tokens) : Option (Batch × Tokens) := do
  if let some tail := consume "if (lane_count) {" ts then return (.all,tail)
  if let some ts := consume "while (lane_count) { const uint64_t lane_batch =" ts then
    let (e,.symbol ";" :: rest) ← expression {} ts | none
    let .cond _ _ (.literal .u64 n) := e | none
    let cap := number n.toNat.toUInt64
    let count := word (.name "lane_count")
    guard (0 < n && e == .cond (.binary .lt count cap) count cap)
    return (.capped n.toNat,rest)
  let .number w :: ts ← consume "if (lane_count >=" ts | none
  guard (0 < w && w < 2^31)
  if let some tail := consume ") { uint8_t lane_ok = 1;" ts then return (.probe w,tail)
  let ts ← literal w (← consume ") { while (lane_count >=" ts)
  return (.full w,← consume ") { uint8_t lane_ok = 1;" ts)

private def ref (b : Batch) : Tokens → Option Tokens := match b with
  | .full k | .probe k => literal k
  | .capped _ => ident "lane_batch"
  | .all => ident "lane_count"

private def conditional : Batch → Bool
  | .full _ | .probe _ => true
  | _ => false

private def partialType : String → Option Method
  | "uint8_t" => some .xor8
  | "uint16_t" => some .add16
  | "uint32_t" => some .add32
  | "uint64_t" => some .add64
  | _ => none

private def partDecl (ts : Tokens) : Option ((String × Method) × Tokens) := do
  let .name t :: .name key :: tail := ts | none
  guard (Scalar.Lexer.identifier key && key.startsWith "part")
  return ((key,← partialType t),← consume "= 0;" tail)

private def store : Tokens → Option (String × Tokens)
  | .name "uint64_t" :: .name id :: ts => do
    guard (Scalar.Lexer.identifier id && id.startsWith "last")
    return (id,← consume "= 0;" ts)
  | _ => none

private def head (w : Batch) (ts : Tokens) : Option Tokens := do
  let after_ ← ref w (← consume "for (uint64_t lane = 0; lane <" ts)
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

private def sumLane (d : String × Method) (ts : Tokens) : Option Tokens := do
  let (e,.symbol ";" :: next) ← expression {} (← consume "=" (← ident d.1 ts)) | none
  guard (e == .binary d.2.op (word (.name d.1)) (word (.name "lv0")))
  return next

private def result (b : Batch) (key : String) (ts : Tokens) : Option (Place × Tokens) := do
  let ts ← consume "= lv0; }" (← ident key ts)
  let next ← if conditional b then consume "if (!lane_ok) break;" ts else some ts
  let (.load (.outer p),.symbol "=" :: rest) ← expression {} next | none
  return (p,← consume ";" (← ident key rest))

private def storePart (d : String × Method) (ts : Tokens) : Option (Place × Tokens) := do
  let (.load (.outer p),.symbol "=" :: ts) ← expression {} ts | none
  let (e,.symbol ";" :: ts) ← expression {} ts | none
  guard (e == .binary d.2.op (word p) (word (.name d.1)))
  return (p,ts)

private def advance (r : Window) (w : Batch) (ts : Tokens) : Option Tokens := do
  let (.load (.outer cursor),.symbol "+=" :: rest) ← expression {} ts | none
  guard (cursor == r.cursor)
  let rest ← consume ";" (← ref w rest)
  let rest ← if w = .all then some rest else consume ";" (← ref w (← consume "lane_count -=" rest))
  consume (if w matches .full _ then "} }" else "}") rest

private def protectedNames (last : String) := ["lane_count","lane_batch","capacity","available","lane","lane_ok","lv0",last]

private def distinct (ids : List String) : Place → Bool
  | .name id | .deref (.name id) => !ids.contains id
  | _ => false

private def readGroup (r : Window) (size : Batch) (fuel : Nat) (ts : Tokens) : Option (Lap × Tokens) := do
  let (local_,ts) ← store ts
  let (acc,ts) := match partDecl ts with
    | some (part_,tail) => (some part_,tail)
    | none => (none,ts)
  let ts ← load r (← head size ts)
  let (checks,ts) ← if conditional size then trials fuel ts else some ([],ts)
  let ts ← match acc with | none => some ts | some d => sumLane d ts
  let (dst,ts) ← result size local_ ts
  let (target,ts) ← match acc with
    | none => some (none,ts)
    | some d => do
      let (p,ts) ← storePart d ts
      pure (some p,ts)
  let names := (acc.map Prod.fst).toList ++ protectedNames local_
  guard ([r.source,r.cursor,dst].all (distinct names) && target.all (distinct names))
  if let .arg limit := r.limit then guard (distinct names limit)
  return (⟨dst,checks,(acc.map Prod.snd).getD .add64,target⟩,← advance r size ts)

/-- Each full-group loop leaves the remaining count and cursor to the
    next loop. All groups must implement exactly the same lap. -/
private def groups (r : Window) (wrapped : Bool) : Nat → Tokens → Option (Plan × Tokens)
  | 0,_ => none
  | fuel+1,ts => do
    let (size,ts) ← width ts
    guard (!size.once || wrapped)
    let (lap,ts) ← readGroup r size fuel ts
    let close := if wrapped then consume "} while (0);" ts else some ts
    if let some tail := close.bind r.after then
      let .name fallback :: .symbol ":" :: _ := tail | none
      return (⟨lap,r,[size],fallback⟩,tail)
    guard (conditional size)
    let (more,tail) ← groups r wrapped fuel ts
    guard (lap == more.toLap)
    return ({more with batches := size :: more.batches},tail)

def read (r : Window) (ts : Tokens) :=
  match consume "do {" ts with
  | some rest => groups r true rest.length rest
  | none => groups r false ts.length ts

end Vive.C.Views.Lanes
