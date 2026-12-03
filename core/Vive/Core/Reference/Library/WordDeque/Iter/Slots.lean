-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Iter.Model

/-! Partition anchored steps by exhaustion and physical wrap. The
    two paths through a wrap represent the same logical advance. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Iter
open Adapter

inductive Case where | exhausted | active (wrap : Bool)
  deriving DecidableEq
def Case.live : Case → Bool | .exhausted => false | .active _ => true
def classify (r : Request) := if r.live then Case.active (decide r.wraps) else .exhausted
abbrev Input := Sample classify

theorem eligible (x : Input (.active wrap)) : x.val.live ∧ decide x.val.wraps = wrap := by
  have h := x.property
  unfold classify at h
  split at h
  · exact ⟨by assumption,Case.active.inj h⟩
  · contradiction
theorem exhausted (x : Input .exhausted) : ¬x.val.live := by
  have h := x.property
  unfold classify at h
  split at h <;> first | contradiction | assumption

inductive Mark where | head | cap | len | front | count | inc | rem | sum | back | leftWord | rightWord
  deriving DecidableEq
abbrev Slot := Symbol Mark (Payload Mark Unit)
abbrev Frame := Structured Mark Unit
def view : Slot := .object (.ref (.tuple [.atom (),.word (.ref .head)]))
def reg (n : Mark) : Slot := .word (.ref n)
def lit (n : UInt64) : Slot := .word (.lit n)
def loan (n : Mark) : Slot := .object (.ref (.word (.ref n)))
def role (first : Number Mark) (left : Mark) : Slot :=
  .object (.tuple [.word first,.word (.ref .cap),.word (.ref left)])
def token := role (.ref .front) .count

def values (x : Input s) : Env Mark Unit where
  scalar
    | .head => x.val.deq.head.toUInt64 | .cap => x.val.deq.cap.toUInt64 | .len => x.val.deq.len.toUInt64
    | .front => x.val.front.toUInt64 | .count => x.val.length.toUInt64 | .inc => (x.val.front+1).toUInt64
    | .rem => (x.val.length-1).toUInt64 | .sum => (x.val.front+(x.val.length-1)).toUInt64
    | .back => x.val.back.toUInt64
    | .leftWord => x.val.deq.get x.val.window.first | .rightWord => x.val.deq.get x.val.window.last
  object _ := x.val.deq.image.storage
  policy := x.val.policy
  memory _ := x.val.mem

abbrev env (x : Input s) := (values x).structured

private def updated : Operation → Case → Slot
  | .len,_ | _,.exhausted => token
  | .next,.active wrap => role (if wrap then .lit 0 else .ref .inc) .rem
  | .back,.active _ => role (.ref .front) .rem

private def payload : Operation → Case → Slot
  | .len,_ => reg .count
  | _,.exhausted => lit 0
  | .next,_ => reg .leftWord | .back,_ => reg .rightWord

def pattern (q : Operation) (s : Case) : Pattern Mark (Payload Mark Unit) where
  args := #[view,token,.vacant,.vacant]
  ok := true
  out := #[view,updated q s,lit (if q = .len ∨ s.live then 0 else 1),payload q s]

theorem meaning (q : Operation) (s : Case) (x : Input s) : (pattern q s).eval (env x) = q.spec x.val := by
  cases s with
  | exhausted =>
    have no := exhausted x
    obtain ⟨_,same,back⟩ := x.val.inside.exhausted (Nat.le_of_not_gt no)
    cases q <;> simp only [Operation.spec,Operation.output,Operation.nextWindow,Operation.observed,no,same,back,↓reduceIte] <;> rfl
  | active wrap =>
    obtain ⟨ok,test⟩ := eligible x
    cases q with
    | len => rfl
    | next =>
      simp only [Operation.spec,Operation.output,Operation.nextWindow,Operation.observed,ok,↓reduceIte,Window.token,
        Request.advance_front ok,Request.advance_length ok]
      cases wrap
      · rw [if_neg (of_decide_eq_false test)]; rfl
      · rw [if_pos (of_decide_eq_true test)]; rfl
    | back =>
      simp only [Operation.spec,Operation.output,Operation.nextWindow,Operation.observed,ok,↓reduceIte,Window.token,
        Request.retreat_front ok,Request.retreat_length ok]
      rfl

end Iter

end Vive.Core.Reference.Library.WordDeque
