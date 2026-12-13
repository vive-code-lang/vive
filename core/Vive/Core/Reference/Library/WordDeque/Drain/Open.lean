-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Model

/-! The selected constructor checks ordered endpoints and the
    live bound before transferring the deque. Success and refusal
    each publish one tagged owner beside the scalar snapshots. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain
open Adapter

namespace Open
def classify (r : Request α) := (decide (r.a.toNat ≤ r.b.toNat),decide (r.b.toNat ≤ r.deq.len))
abbrev Input (α : Type) [Resident α] := Sample (classify (α:=α))
def yes (s : Bool × Bool) := s.1 && s.2
theorem allowed (x : Input α s) : permits x.val ↔ yes s := by
  have a := congrArg Prod.fst x.property
  have b := congrArg Prod.snd x.property
  simp only [classify] at a b
  simp only [yes,Bool.and_eq_true,←a,←b,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.order,h.bound⟩,fun h => ⟨h.1,h.2⟩⟩

inductive Mark where | first | stop | head | len | cap
  deriving DecidableEq
abbrev Part := Payload Mark Unit
abbrev Slot := Symbol Mark Part
def reg (n : Mark) : Slot := .word (.ref n)
def field (n : Mark) : Part := .word (.ref n)
def owner : Part := .tuple [.atom (),field .head]
def received : Part := .tuple [.atom (),field .head,field .first,field .stop,field .first,field .stop]
def result (ok : Bool) : Slot := .object (.tuple [.word (.lit (if ok then 0 else 1)),if ok then received else owner])
def values (x : Input α s) : Env Mark Unit where
  scalar
    | .first => x.val.a | .stop => x.val.b | .head => x.val.deq.head.toUInt64
    | .len => x.val.deq.len.toUInt64 | .cap => x.val.deq.cap.toUInt64
  object _ := x.val.deq.image.storage
  policy := x.val.policy
  memory _ := x.val.mem
abbrev env (x : Input α s) := (values x).structured
private def metrics : Image.Metrics (values (α:=α) (s:=s)) () α :=
  ⟨fun x => x.val.deq.image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private theorem order (x : Input α s) : IR.Cmp.le.eval x.val.a x.val.b = s.1 := by
  simpa using (cmp_le x.val.a.toNat_lt x.val.b.toNat_lt).trans (congrArg Prod.fst x.property)
private theorem inside (x : Input α s) : IR.Cmp.le.eval x.val.b x.val.deq.len.toUInt64 = s.2 := by
  simpa using (cmp_le x.val.b.toNat_lt x.val.valid.length).trans (congrArg Prod.snd x.property)

private theorem transferred (x : Input α s) (h : permits x.val) :
    (env x).value (result true) = choice true (created x.val).owner := by
  have backing : (created x.val).image.storage = x.val.deq.image.storage := Cursor.open_storage _ h
  have a : (interval x.val).first.toUInt64 = x.val.a := UInt64.ofNat_toNat
  have b : (interval x.val).stop.toUInt64 = x.val.b := UInt64.ofNat_toNat
  rw [Cursor.owner,backing]
  unfold created Cursor.create; dsimp only; rw [a,b]; rfl

def pattern (s : Bool × Bool) : Pattern Mark Part :=
  ⟨#[.object owner,reg .first,reg .stop,.vacant],true,#[.vacant,reg .first,reg .stop,result (yes s)],0⟩
private theorem meaning (s) (x : Input α s) : (pattern s).eval (env x) = start x.val := by
  unfold pattern start startOut
  by_cases ok : permits x.val
  · rw [if_pos ok,(allowed x).mp ok,←transferred x ok]; rfl
  · have no : yes s = false := Bool.eq_false_iff.mpr (mt (allowed x).mpr ok)
    rw [if_neg ok,no]; rfl

def paths (p : Checked) : Cases (start (α:=α)) (Bool × Bool) Mark Part p where
  all := [(false,false),(false,true),(true,false),(true,true)]
  covers := by rintro ⟨_ | _,_ | _⟩ <;> decide
  classify := classify
  world _ := env
  pattern := pattern
  meaning := meaning
  reader s := {
    compare := fun op a b => match op,a,b with
      | .le,.ref .first,.ref .stop => some ⟨s.1,order⟩
      | .le,.ref .stop,.ref .len => some ⟨s.2,inside⟩
      | _,_,_ => none
    primitive := fun op f m => metrics.effect? op f m <|> structured? values op f m }
end Open

end Drain

end Vive.Core.Reference.Library.WordDeque
