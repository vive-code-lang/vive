-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Access.Reader

/-! The ordinary supplied byte workers report an explicit word on both
    exits. Their return status and write effect are independent. -/
namespace Vive.Core.Reference.Library.Bytes.Access
open Adapter

structure Answer where
  success : Bool
  value : UInt64
  final : Memory

inductive Operation where
  | length | load | store | writeThenRefuse
  deriving DecidableEq, Repr

namespace Operation

def answer (op : Operation) (x : Probe) : Answer :=
  match op with
  | .length => ⟨true,x.view.length.toUInt64,x.mem⟩
  | .load => if x.readable then ⟨true,x.prior,x.mem⟩ else ⟨false,11,x.mem⟩
  | .store => if x.storable then ⟨true,x.value,x.after⟩ else ⟨false,7,x.mem⟩
  | .writeThenRefuse => if x.storable then ⟨false,19,x.after⟩ else ⟨false,7,x.mem⟩

def slots (op : Operation) (x : Probe) (result : Option Value) : Slots :=
  match op with
  | .length => #[view x.view,result]
  | .load => #[view x.view,word x.index,result]
  | .store | .writeThenRefuse => #[view x.view,word x.index,word x.value,result]

def call (op : Operation) (x : Probe) : Adapter.Call :=
  let reply := op.answer x
  ⟨op.slots x none,x.mem,x.policy,0,reply.success,op.slots x (word reply.value),reply.final⟩

abbrev Certificate (p : Checked) (q : CheckedProc) (op : Operation) := Implementation op.call p q

/-- All four operations preserve their input positions. On a valid
    write, `writeThenRefuse` reports error 19 in the modified memory.
    An unrepresentable byte or invalid position yields 7 before a write. -/
theorem Certificate.exec (proof : Certificate p q op) (x : Probe) (enough : proof.cost.fixed ≤ fuel) :
    let reply := op.answer x
    Returns p x.policy fuel (Machine.frame q (op.slots x none)) x.mem
      reply.success (op.slots x (word reply.value)) reply.final :=
  (proof.executes x).extend enough

private abbrev Groups := Bool × Bool
private def classify (x : Probe) := (x.readable,x.storable)
private abbrev Input (s : Groups) := Sample classify s
private def probe (x : Input s) := x.val
private def extra (_ : Input s) (_ : Unit) : UInt64 := 0

private def fields (op : Operation) (result : Slot Unit) : Frame Unit :=
  match op with
  | .length => #[object,result]
  | .load => #[object,reg .index,result]
  | .store | .writeThenRefuse => #[object,reg .index,reg .value,result]

private def pattern (op : Operation) (s : Groups) : Pattern (Label Unit) Unit :=
  let result (ok : Bool) (w : Slot Unit) (m := 0) := Pattern.mk (op.fields .vacant) ok (op.fields w) m
  match op with
  | .length => result true (reg .extent)
  | .load => if s.1 then result true (reg .prior) else result false (lit 11)
  | .store => if s.2 then result true (reg .value) 1 else result false (lit 7)
  | .writeThenRefuse => if s.2 then result false (lit 19) 1 else result false (lit 7)

private theorem meaning (op : Operation) (s : Groups) (x : Input s) :
    (op.pattern s).eval (world probe extra x) = op.call x.val := by
  obtain ⟨x,rfl⟩ := x
  cases op <;> simp only [pattern,call,answer,classify]
  case length => rfl
  all_goals split <;> rfl

private def focus (s : Groups) : Focus (probe (s := s)) extra :=
  ⟨.ref .index,s.1,s.2,fun _ => rfl,fun x => congrArg Prod.fst x.property,fun x => congrArg Prod.snd x.property⟩

private def paths (op : Operation) (p : Checked) : Cases op.call Groups (Label Unit) Unit p where
  all := [(false,false),(true,false),(true,true),(false,true)]
  covers := by rintro ⟨x,y⟩; cases x <;> cases y <;> decide
  classify := classify
  world _ := world probe extra
  pattern := op.pattern
  meaning := op.meaning
  reader s := { primitive := (focus s).effect }

def certify? (op : Operation) (p : Checked) (q : CheckedProc) : Option (Certificate p q op) :=
  (op.paths p).certify? q

end Operation
end Vive.Core.Reference.Library.Bytes.Access
