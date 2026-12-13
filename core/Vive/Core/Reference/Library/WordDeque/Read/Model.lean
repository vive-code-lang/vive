-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Scalar
import Vive.Core.Reference.Library.Adapter.Structure

/-! Logical reads and release. Lookup returns the indexed word or the
    singleton error, and length and capacity report distinct counts. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Read
open Adapter

inductive Query where | len | capacity | get | release
  deriving DecidableEq

def Query.all : List Query := [.len,.capacity,.get,.release]
def Query.name : Query → String | .len => "len" | .capacity => "capacity" | .get => "get" | .release => "release"
def Query.arity : Query → Arity | .get => .one | _ => .zero
def Query.shared (q : Query) := decide (q ≠ .release)
def Query.value (r : Request) : Query → Option UInt64
  | .len => some r.deq.len.toUInt64 | .capacity => some r.deq.cap.toUInt64
  | .get => r.deq.items[r.a.toNat]? | .release => some 0
def Query.owner (q : Query) (r : Request) := if q.shared then some r.deq.view else none
def Query.final (q : Query) (r : Request) := if q.shared then r.mem else r.deq.disposed r.mem
def Query.spec (q : Query) (r : Request) := r.call q.shared q.arity (q.owner r) (q.value r) (q.final r) 0
abbrev Certificate (p : Checked) (proc : CheckedProc) (q : Query) := ScalarCall q.shared q.arity q.spec p proc

inductive Mark where | head | index | len | cap | sum | bucket | item
  deriving DecidableEq
variable {α : Type} [Resident α]
def hit (r : Request α) := decide (r.a.toNat < r.deq.len)
abbrev Input (α : Type) [Resident α] := Sample (hit (α:=α))
abbrev Slot := Symbol Mark (Payload Mark Bool)
abbrev Frame := Structured Mark Bool
def owner : Payload Mark Bool := .tuple [.atom false,.word (.ref .head)]
def reg (n : Mark) : Slot := .word (.ref n)
def lit (n : UInt64) : Slot := .word (.lit n)
def loan (α : Type) [Resident α] : Slot := Resident.loan α .item true
def ref : Slot := .object (.ref owner)

def values (x : Input α s) : Env Mark Bool where
  scalar
    | .head => x.val.deq.head.toUInt64 | .index => x.val.a
    | .len => x.val.deq.len.toUInt64 | .cap => x.val.deq.cap.toUInt64
    | .sum => (x.val.deq.head+x.val.a.toNat).toUInt64
    | .bucket => (x.val.deq.pos x.val.a.toNat).toUInt64
    | .item => Resident.number (x.val.deq.get x.val.a.toNat)
  object item := if item then Resident.value (x.val.deq.get x.val.a.toNat) else x.val.deq.image.storage
  policy := x.val.policy
  memory i := if i = 0 then x.val.mem else Reference.release x.val.deq.owner x.val.mem

abbrev env (x : Input α s) := (values x).structured

theorem loaned (x : Input α s) : (env x).value (loan α) =
    some (.reference (Resident.value (x.val.deq.get x.val.a.toNat))) :=
  Resident.loaned (values x) _ rfl rfl

private def returned (s : Bool) : Query → Slot
  | .len => reg .len | .capacity => reg .cap | .get => if s then reg .item else lit 0 | .release => lit 0

private def frame (q : Query) (receiver tag payload : Slot) := q.arity.frame receiver (reg .index) (reg .index) tag payload

def pattern (q : Query) (s : Bool) : Pattern Mark (Payload Mark Bool) where
  args := frame q (if q.shared then ref else .object owner) .vacant .vacant
  ok := true
  out := frame q (if q.shared then ref else .vacant) (lit (if q = .get ∧ s = false then 1 else 0)) (returned s q)
  final := if q.shared then 0 else 1

theorem meaning (q : Query) (s : Bool) (x : Input UInt64 s) : (pattern q s).eval (env x) = q.spec x.val := by
  cases q <;> try rfl
  case release => unfold Query.spec Query.final; rw [←Ring.release]; rfl
  have h : decide (x.val.a.toNat < x.val.deq.items.length) = s := x.property
  have answer : x.val.deq.items[x.val.a.toNat]? = if s then some (x.val.deq.get x.val.a.toNat) else none := by
    by_cases ok : x.val.a.toNat < x.val.deq.items.length <;> simp [←h,ok,Ring.get]
  unfold Query.spec Query.value
  rw [answer]
  cases s <;> rfl

end Read

end Vive.Core.Reference.Library.WordDeque
