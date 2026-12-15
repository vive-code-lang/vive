-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Ordered
import Vive.C.Scalar.Ordered.Trips
import Vive.C.Scalar.Ordered.Span
import Vive.C.Scalar.Ordered.Span.Formula

/-! Test the preheader in emitted order. Entry comparisons precede
    the inline or runtime count. Only a successful count supplies
    the private lap variable used by later size and span tests. -/
namespace Vive.C.Views.Preheader

open Scalar (Expr Lookup)
open Scalar.Ordered (CountParams)

structure Span where
  extent : Expr
  width : UInt64
  base : Expr
  subtractBase : Bool
  scale : UInt64
  subtractOffset : Bool
  offset : UInt64
  down : Bool
  step : UInt64
  deriving Repr, DecidableEq

inductive Clause where
  | scalar (e : Expr)
  | window (s : Span)
  deriving Repr, DecidableEq

structure Guard where
  before : List Expr
  count : Scalar.Ordered.Count
  after : List Clause
  deriving Repr, DecidableEq

structure Dispatch extends Guard where
  yes : String
  no : String
  deriving Repr, DecidableEq

def Dispatch.edges (d : Dispatch) : C.Views.Edges := ⟨d.yes,d.no⟩

structure Helpers where
  count : UInt64 → UInt64 → CountParams → Option Scalar.Ordered.Runtime.Outcome
  span : Scalar.Ordered.Span.Arguments → Option Bool

def standard : Helpers := ⟨fun x y p => some (Scalar.Ordered.Trips.result x y p),fun a => some a.accepts⟩

def supplied (trip : Scalar.Ordered.Trips.Checked header) (span : Scalar.Ordered.Span.Checked header) : Helpers :=
  ⟨trip.run,span.run⟩

def local_ (get : Lookup) (value : Option UInt64) : Lookup := fun place =>
  if place = .outer (.name "laps") then value.map fun n => ⟨.u64,some n.toNat,true⟩ else get place

def count (h : Helpers) (get : Lookup) : Scalar.Ordered.Count → Option (Option UInt64)
  | .inline a b => (value get (Scalar.Ordered.distance a b)).map some
  | .runtime x y p => do
    let result ← h.count (← value get x) (← value get y) p
    if result.admitted then return some (← result.value)
    return none

def Span.args (s : Span) (get : Lookup) (k : UInt64) : Option Scalar.Ordered.Span.Arguments := do
  return ⟨k,← value get s.extent,s.width,← value get s.base,s.subtractBase,s.scale,s.subtractOffset,s.offset,s.down,s.step⟩

def clause (h : Helpers) (get : Lookup) (k : UInt64) : Clause → Option Bool
  | .scalar e => test get e
  | .window a => (a.args get k).bind h.span

def every (test_ : α → Option Bool) : List α → Option Bool
  | [] => some true
  | e::tail => do
    if ← test_ e then every test_ tail else return false

def Guard.eval (g : Guard) (h : Helpers) (get : Lookup) : Option (Option UInt64) := do
  let base := local_ get none
  unless ← every (test base) g.before do return none
  let some k ← Preheader.count h base g.count | return none
  let go ← every (clause h (local_ get (some k)) k) g.after
  return if go then some k else none

def Dispatch.choose (d : Dispatch) (get : Lookup) (h : Helpers := standard) :=
  (d.toGuard.eval h get).map fun ok => if ok.isSome then d.yes else d.no

/-- For an extent-only gate the copied loop supplies the two trip
    operands. Computing their distance cannot change the chosen edge. -/
def Dispatch.direct (terms : List Expr) (hi lo : Expr) (dst : Edges) : Dispatch :=
  ⟨⟨terms,.inline hi lo,[]⟩,dst.yes,dst.no⟩

end Vive.C.Views.Preheader
