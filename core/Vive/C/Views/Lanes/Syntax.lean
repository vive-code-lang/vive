-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Lanes.Reduction
import Vive.C.Scalar.Scope.References
import Vive.Identifier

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

structure Track where
  term : String
  value : Place
  total : Place
  deriving Repr, DecidableEq

structure Counts where
  cap : Nat
  bindings : List (String × Expr)
  a : Track
  b : Track
  deriving Repr, DecidableEq


structure Plan extends Lap where
  range : Window
  batches : List Batch
  fallback : String
  counts : Option Counts := none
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

private def localByte : Read (String × Expr) := do
  skip "const uint8_t"
  let name ← named
  guard (Scalar.Lexer.identifier name)
  let expr ← arg "="
  skip ";"
  return (name,expr)

private def partialTerm (part_ : String) (m : Method) : Read String := do
  guard ((← named) == part_)
  let .binary op lhs (.load (.outer (.name rhs))) ← arg "=" | failure
  guard (op == m.op && lhs == word (.name part_))
  skip ";"
  return rhs

private def save (dst src : String) : Read Unit := do
  guard ((← named) == dst)
  expect "=" (word (.name src))
  skip ";"

private def publish (key : String) : Read Place := do
  let .load (.outer p) ← arg "" | failure
  expect "=" (word (.name key))
  skip ";"
  return p

private def result (b : Batch) (key : String) : Read Place := do
  save key "lv0"
  skip "}"
  if conditional b then skip "if (!lane_ok) break;"
  publish key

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

private def many (read : Read α) : Read (List α) := fun ts => some (Scalar.TokenReader.many read ts)

private def readGroup (r : Window) (b : Batch) : Read Lap := do
  skip "uint64_t"
  let local_ ← localName "last"
  let acc ← optional partDecl
  load r b
  let checks ← if conditional b then many trial else pure []
  if let some d := acc then guard ((← partialTerm d.1 d.2) == "lv0")
  let dst ← result b local_
  let target ← acc.mapM storePart
  let visible := Read.visible ((acc.map Prod.fst).toList ++
    ["lane_count","lane_batch","capacity","available","lane","lane_ok","lv0",local_])
  guard ([r.source,r.cursor,dst].all visible && target.all visible && r.limit.allowed visible)
  advance r b
  return ⟨dst,checks,(acc.map Prod.snd).getD .add64,target⟩

/-- All groups must implement the same lap and end at the scalar header. -/
private def groups (r : Window) (wrapped : Bool) : Fuel → Read Plan
  | .done => failure
  | .more next => do
    let size ← width
    guard (!size.once || wrapped)
    let lap ← readGroup r size
    let close := if wrapped then skip "} while (0);" else pure ()
    if let some end_ ← optional (close *> r.after) then return ⟨lap,r,[size],end_,none⟩
    guard (conditional size)
    let more ← groups r wrapped (next ())
    guard (lap == more.toLap)
    return {more with batches := size :: more.batches}

private def keys (ty stem : String) (n : Nat) : Read (List String) :=
  (List.replicate n ()).mapM fun _ => skip ty *> localName stem

private def terms (left right x y z : String) : Read (String × String) := do
  let a ← partialTerm left .add32
  let b ← partialTerm right .add32
  save x "lv0"
  save y a
  save z b
  skip "}"
  return (a,b)

/-- A conditional or short-circuit expression can mention an unevaluated
    operand. Include those names when checking declaration order. -/
private def bound (seen : List String) : List (String × Expr) → Bool
  | [] => true
  | (k,e) :: more =>
    (Scalar.Scoped.references e).all (fun o => match o with
      | .outer (.name id) => seen.contains id
      | _ => false) && bound (k :: seen) more

private def countFields (r : Window) (cap : Nat) (locals : List (String × Expr))
    (x y z left right : String) : Read (Place × Counts) := do
  let (a,b) ← terms left right x y z
  let last ← publish x
  let f ← publish y
  let g ← publish z
  let u ← storePart (left,.add32)
  let v ← storePart (right,.add32)
  let names := ["lane_count","lane_batch","capacity","available","lane","lv0",x,y,z,left,right] ++ locals.map Prod.fst
  let visible := Read.visible names
  guard (bound ["lv0"] locals && allDistinct names && [r.source,r.cursor,last,f,g,u,v].all visible && r.limit.allowed visible)
  return (last,⟨cap,locals,⟨a,f,u⟩,⟨b,g,v⟩⟩)

/-- Two predicate counts keep the sampled byte and both last flags. -/
private def paired (r : Window) : Read Plan := do
  let .capped cap ← width | failure
  let size := Batch.capped cap
  let [x,y,z] ← keys "uint64_t" "last" 3 | failure
  let [left,right] ← keys "uint32_t" "part" 2 | failure
  load r size
  let locals ← many localByte
  let (last,c) ← countFields r cap locals x y z left right
  advance r size
  let end_ ← r.after
  return ⟨⟨last,[],.add64,none⟩,r,[size],end_,some c⟩

def read (r : Window) : Read Plan := do
  let wrapped ← accept "do {"
  let single := groups r wrapped (.length (← get))
  if wrapped then single else single <|> paired r

end Vive.C.Views.Lanes
