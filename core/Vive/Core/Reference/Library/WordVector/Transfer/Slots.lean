-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Transfer.Properties
import Vive.Core.Reference.Library.WordVector.Cursor.Primitive

/-! Symbolic inputs track both owners across the call, including the
    new sum payload on a successful split. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Transfer
open Adapter

inductive Mark where | cut | len | count
  deriving DecidableEq
inductive State where | source | target | reserved | cursor | kept | joined
  deriving DecidableEq

abbrev Frame := Structured Mark State
abbrev Slot := Symbol Mark (Payload Mark State)
def obj (v : State) : Slot := .object (.atom v)
def reg (k : Mark) : Slot := .word (.ref k)
def lit (n : UInt64) : Slot := .word (.lit n)

structure Label where
  ready : Bool
  acquired : Bool
  deriving DecidableEq

def label (r : Request q) : Label := ⟨r.ready,r.acquire.ok⟩
abbrev Input (q : Operation) := Sample (label (q := q))
variable {q : Operation} {s : Label}

theorem Input.ready (x : Input q s) : x.val.ready = s.ready := congrArg Label.ready x.property
theorem Input.ok (x : Input q s) : x.val.acquire.ok = s.acquired := congrArg Label.acquired x.property

def values (x : Input q s) : Env Mark State where
  scalar
    | .cut => x.val.index
    | .len => x.val.source.len.toUInt64
    | .count => x.val.units.toUInt64
  object
    | .source => x.val.source.owner
    | .target => x.val.dest.owner
    | .reserved => x.val.acquire.vec.owner
    | .cursor => Cursor.start x.val.source x.val.index.toNat
    | .kept => x.val.kept.owner
    | .joined => x.val.moved.owner
  policy := x.val.policy
  memory i := if i = 0 then x.val.mem else x.val.acquire.mem
  units := x.val.units

abbrev env (x : Input q s) := (values x).structured

def pattern (q : Operation) (s : Label) : Pattern Mark (Payload Mark State) where
  args := if q = .append then #[obj .target,obj .source,.vacant,.vacant] else #[obj .source,reg .cut,.vacant]
  ok := true
  out :=
    let moved := s.ready && s.acquired
    let source := if moved then obj .kept else obj .source
    if q = .append then
      let dst := if s.ready then if s.acquired then obj .joined else obj .reserved else obj .target
      #[dst,source,lit (if !s.ready || s.acquired then 0 else 1),lit 0]
    else
      let p := if moved then Payload.tuple [.word (.lit 0),.atom .joined] else .tuple [.word (.lit 1),.word (.lit 0)]
      #[source,reg .cut,p.symbol]
  final := if s.ready then 1 else 0

theorem meaning (q : Operation) (s : Label) (x : Input q s) :
    (pattern q s).eval (env x) = x.val.spec := by
  simp only [Request.spec,Request.output,Request.final,Request.returned,Request.remainder,Request.joined,Request.ok,x.ready,x.ok]
  cases q <;> rcases s with ⟨_ | _,_ | _⟩ <;> rfl

end Transfer

end Vive.Core.Reference.Library.WordVector
