-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Exchange.Plan

namespace Vive.C.Filling
open Scalar (Place Expr)
open Exchange (len load le)

inductive Order where
  | linear
  | aligned (power span : Nat)
  | prefix (head span : Nat)
  deriving Repr, DecidableEq

structure Block where
  dst : Place
  first : Option Expr
  stop : Expr
  seed : Place
  fields : List String
  elem : String
  order : Order
  yes : String
  no : String
  deriving Repr, DecidableEq

def Block.captures (b : Block) (paths : List Compaction.Rearrange.Path) :=
  b.fields = [] ∨ paths = b.fields.map (fun name => [name])

instance : Decidable (Block.captures b paths) := by unfold Block.captures; infer_instance

def Block.capacity (b : Block) := load (.field b.dst "cap")
def Block.guard_ (b : Block) :=
  let fits := le b.stop b.capacity
  match b.first with
  | none => fits
  | some lo => .andAlso (.andAlso (le lo b.stop) (le lo (len b.dst))) fits

namespace Parser
open Scalar (Place)
open Read (after equal skip named number)

private def group (n : Nat) (where_ : Read Unit) : Read Unit := do
  equal (after "for (size_t j = 0; j <" number) n
  skip "; ++j) { dst["
  where_
  skip "+ j] = value; }"

private def lower (n : Nat) := group n (skip "0")
private def upper (n : Nat) := group n (equal (after "count -" number) n)

private def short : Nat → Read Unit
  | 0 => lower 4 *> skip "if (count > 4) {" *> upper 4 *> skip "}"
  | p+1 => do
    let n := 2^(p+3)
    equal (after "if (count >" number) n
    skip ") {"
    lower n
    upper n
    skip "} else {"
    short p
    skip "}"

private def width : Read Nat := do
  let k ← after "const size_t width = count <" number
  guard (k > 0)
  equal (after "? count :" number) k
  skip ";"
  return k

private def reuse (fixed : Option Nat) : Read Nat := do
  skip "for (size_t k = width; k < count; ) { size_t n = count-k <"
  let span ← match fixed with
    | some k => do
      equal number k
      equal (after "? count-k :" number) k
      pure k
    | none => do
      let k ← after "k ? count-k : k; if (n >" number
      guard (0 < k)
      equal (after ") n =" number) k
      pure k
  skip "; (memcpy)(dst+k, dst, n * sizeof value); k += n; }"
  return span-1

private def middle (n : Nat) : Read Unit := do
  equal (after "const size_t skip =" number) n
  equal (after "- (((uintptr_t)dst / sizeof(*dst)) %" number) n
  if n == 8 then
    equal (after "); for (size_t k = 0; k != (width-skip-1)/" number) (2*n)
    equal (after "*" number) (2*n)
    skip "; ++k) { dst[skip + k] = value; }"
  else
    equal (after "); for(size_t k=skip; k<width-" number) n
    equal (after "; k +=" number) n
    skip ") {"
    group n (skip "k")
    skip "}"

private def window (n : Nat) : Read Nat := do
  equal (after ") { if (count >" number) (2*n)
  let k ← after ") {" width
  guard (2*n < k)
  let tail := if n == 8 then 2*n else n
  if n == 8 then lower n
  group tail (equal (after "width -" number) tail)
  middle n
  if n != 8 then lower n
  reuse (some k)

private def bands : Read Order := do
  skip "if (count < 4) { dst[0] = value; dst[count/2] = value; dst[count-1] = value; } else"
  let n ← after "if (count >" number
  let p := n.log2 - 3
  guard (n = 2^(p+3))
  let span ← window n
  skip "} else {"
  upper n
  lower n
  skip "} } else {"
  short p
  skip "}"
  return .aligned p span

private def backing (elem : String) : Read Place := do
  equal (after "((" named) elem
  let .field obj "data" ← after "*)" Read.load | failure
  skip ")"
  return obj

private def plain (elem : String) : Read (Place × List String × Place × Order) := do
  let seed ← after "value =" Read.load
  skip "; for (size_t j=0; j<count; ++j) {"
  let dst ← backing elem
  skip "[start+j] = value; }"
  return (seed,[],dst,.linear)

private def repeatPrefix : Read Order := do
  let k ← width
  skip "for (size_t j = 0; j < width; ++j) { dst[j] = value; }"
  return .prefix (k-1) (← reuse none)

private def schedule : Read Order :=
  bands <|> repeatPrefix <|>
    (skip "size_t n = count; do { *dst++ = value; } while (--n);" *> pure .linear)

private def product (elem : String) : Read (Place × List String) := do
  equal (after "VV_LITERAL(" named) elem
  let .field seed name ← after ") {" Read.load | failure
  let rest ← Read.many (after "," Read.load)
  let names ← liftM (rest.mapM fun p => do
    let .field src member := p | none
    guard (src = seed)
    return member)
  skip "}"
  return (seed,name::names)

private def capture (elem : String) : Read (Place × List String) := do
  if ← Read.accept "value =" then return ← product elem <|> ((·,[]) <$> Read.load)
  let seed ← after "(memcpy)(&value,&" Read.load
  skip ",sizeof value)"
  return (seed,[])

private def buffered (elem : String) : Read (Place × List String × Place × Order) := do
  let (seed,fields) ← capture elem
  equal (after ";" named) elem
  let dst ← after "*restrict dst =" (backing elem)
  skip "+ start;"
  return (seed,fields,dst,← schedule)

private def bounds : Read (Scalar.Expr × Scalar.Expr) := do
  let .binary .lt lo hi ← Read.arg "if (" | failure
  Read.expect ") { const size_t start =" lo
  Read.expect ", end =" hi
  return (lo,hi)

private def grow (dst : Place) : Read String := do
  let len := Scalar.Place.field dst "len"
  equal (after "if (" Read.load) len
  equal (after "< end)" Read.load) len
  Read.target "= end; }"

private def operand (elem : String) : Read (Place × List String × Place × Order) := plain elem <|> buffered elem

def block : Read Block := do
  let guard_ ← Read.arg "if (!("
  let no ← Read.target "))"
  let (lo,hi) ← bounds
  let elem ← after ", count = end-start;" named
  skip "value;"
  let (seed,fields,dst,order) ← operand elem
  let yes ← grow dst
  let first := if guard_ matches .andAlso .. then some lo else none
  let b := Block.mk dst first hi seed fields elem order yes no
  guard (b.guard_ = guard_ ∧ first.getD (Exchange.len dst) = lo)
  return b

def packet := Read.complete block

end Parser
end Vive.C.Filling
