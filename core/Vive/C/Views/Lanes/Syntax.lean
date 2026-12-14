-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Lanes.Reduction

/-! Read the physical batch, its optional inclusion predicates,
    and an optional reduction with a local partial result. -/
namespace Vive.C.Views.Lanes
open Scalar (Place Expr)
open Read (accept arg expect skip named next)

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

private def width : Read Batch := do
  if ← accept "if (lane_count) {" then return .all
  if ← accept "while (lane_count) { const uint64_t lane_batch =" then
    let e ← arg ""
    let .cond _ _ (.literal .u64 n) := e | failure
    let cap := number n.toNat.toUInt64
    let count := word (.name "lane_count")
    guard (0 < n && e == .cond (.binary .lt count cap) count cap)
    skip ";"
    return .capped n.toNat
  skip "if (lane_count >="
  let .number w ← next | failure
  guard (0 < w && w < 2^31)
  let full ← accept ") { while (lane_count >="
  if full then guard ((← next) == .number w)
  skip ") { uint8_t lane_ok = 1;"
  return if full then .full w else .probe w

private def ref (b : Batch) : Read Unit := do
  let want : Scalar.Token := match b with
    | .full k | .probe k => .number k
    | .capped _ => .name "lane_batch"
    | .all => .name "lane_count"
  guard ((← next) == want)

private def conditional : Batch → Bool
  | .full _ | .probe _ => true
  | _ => false

private def partialType : String → Option Method
  | "uint8_t" => some .xor8
  | "uint16_t" => some .add16
  | "uint32_t" => some .add32
  | "uint64_t" => some .add64
  | _ => none

private def localName (stem : String) : Read String := do
  let id ← named
  guard (Scalar.Lexer.identifier id && id.startsWith stem)
  skip "= 0;"
  return id

private def partDecl : Read (String × Method) := do
  let some method := partialType (← named) | failure
  return (← localName "part",method)

private def load (r : Window) (b : Batch) : Read Unit := do
  skip "for (uint64_t lane = 0; lane <"
  ref b
  skip "; ++lane) { const uint8_t lv0 = (uint64_t)"
  guard (r.source == .name (← named))
  expect ".data[" (.binary .add (word r.cursor) (word (.name "lane")))
  skip "];"

private def trial : Read Expr := do
  let e ← arg "lane_ok &="
  skip ";"
  return e

private def sumLane (d : String × Method) : Read Unit := do
  guard ((← named) == d.1)
  expect "=" (.binary d.2.op (word (.name d.1)) (word (.name "lv0")))
  skip ";"

private def result (b : Batch) (key : String) : Read Place := do
  guard ((← named) == key)
  skip "= lv0; }"
  if conditional b then skip "if (!lane_ok) break;"
  let .load (.outer p) ← arg "" | failure
  skip "="
  guard ((← named) == key)
  skip ";"
  return p

private def storePart (d : String × Method) : Read Place := do
  let .load (.outer p) ← arg "" | failure
  expect "=" (.binary d.2.op (word p) (word (.name d.1)))
  skip ";"
  return p

private def advance (r : Window) (b : Batch) : Read Unit := do
  expect "" (word r.cursor)
  skip "+="
  ref b
  if b != .all then
    skip "; lane_count -="
    ref b
  if b matches .full _ then skip "; } }" else skip "; }"

private def readGroup (r : Window) (b : Batch) : Read Lap := do
  skip "uint64_t"
  let local_ ← localName "last"
  let acc ← optional partDecl
  load r b
  let checks ← if conditional b then many trial else pure []
  if let some d := acc then sumLane d
  let dst ← result b local_
  let target ← acc.mapM storePart
  let visible := Read.visible ((acc.map Prod.fst).toList ++
    ["lane_count","lane_batch","capacity","available","lane","lane_ok","lv0",local_])
  guard ([r.source,r.cursor,dst].all visible && target.all visible && r.limit.allowed visible)
  advance r b
  return ⟨dst,checks,(acc.map Prod.snd).getD .add64,target⟩
where
  many (test : Read Expr) : Read (List Expr) := fun ts => some (Scalar.TokenReader.many test ts)

/-- All groups must implement the same lap and end at the scalar header. -/
private def groups (r : Window) (wrapped : Bool) : Fuel → Read Plan
  | .done => failure
  | .more next => do
    let size ← width
    guard (!size.once || wrapped)
    let lap ← readGroup r size
    let close := if wrapped then skip "} while (0);" else pure ()
    if let some end_ ← optional (close *> r.after) then return ⟨lap,r,[size],end_⟩
    guard (conditional size)
    let more ← groups r wrapped (next ())
    guard (lap == more.toLap)
    return {more with batches := size :: more.batches}

def read (r : Window) : Read Plan := do
  let wrapped ← accept "do {"
  groups r wrapped (.length (← get))

end Vive.C.Views.Lanes
