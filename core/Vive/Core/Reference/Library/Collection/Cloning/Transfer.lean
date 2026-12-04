-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Builder
import Vive.Core.Reference.Library.Collection.Compacting.Closing

/-! A clone-from slot holds both the source index and the
    destination vacancy. A successful loan yields the source
    resident and the original destination resident together. -/
namespace Vive.Core.Reference.Library.Collection

namespace Cloning

namespace Transfer
open Compacting (Scan)
namespace P
open Compacting.Plan
def role_ (a : Term) (n : Scalar) := tuple [a,bits n]
def here := role_ token index_
def visit : Contract :=
  let args := [some here,none,none,none]
  let hit := done [none,role_ Compacting.Plan.after index_,old,loan]
  let miss := declined args
  paths args (.branch room (whenNext hit miss) miss)
def placed := role_ (role set.revised left) (index_+1)
def put : Contract :=
  let args := [some here,some item,none]
  paths args (.branch (.edit set) (done [none,none,placed]) (declined args))
def close := paths [here,none] (done [none,Compacting.ready cur])
end P
structure Slot where
  scan : Scan
  source : Subarray Value
  pos : UInt64
  item : Value
namespace Slot
variable (s : Slot)
def original := s.source[s.pos.toNat]?
def view := Store.slice s.source
def token := Value.record [s.scan.token,.word s.pos]
def drop := {s with scan:=s.scan.drop}
def inserted := {s with scan:=s.scan.put s.item,pos:=s.pos+1}
def task : Compacting.Task := ⟨s.scan,.word 0,s.item⟩
def call (xs : List (Option Value)) (out : Option (List (Option Value))) (n : Nat := 0) :=
  let fields := fun ys => (some s.view::ys).toArray
  s.task.call (fields xs) (out.map fields) n
def visit := s.call [s.token,none,none,none] <| do
  let value ← s.original
  let old ← s.scan.current
  return [none,some s.drop.token,some old,some (.reference value)]
def put := s.call [s.token,s.item,none] <| if s.scan.holes=0 then none else some [none,none,some s.inserted.token]
def close := s.call [s.token,none] (some [none,some s.scan.vector]) s.scan.size
def env : Input := {s.task.env with
  store:=fun k=>match k.kind with | .slice=>s.source | f=>s.scan.storage f
  scalar:=fun k=>if k="at" then s.pos else s.scan.left.toUInt64}
local notation "r" => s.env
theorem loaned (h : s.original=some x) : value r loan=Value.reference x := by
  change Value.reference (s.original.getD _)=_; rw [h]; rfl
theorem dropped (h : s.scan.current=some x) : value r (P.role_ Compacting.Plan.after index_)=s.drop.token := by
  have eq : value r Compacting.Plan.after=s.scan.drop.token := s.task.after h
  simp [P.role_,eq]; rfl
theorem picked : P.visit.spec r=s.visit := by
  have select : Question.test r room=s.original.isSome := rfl
  have empty : Question.test r (.cmp .eq Compacting.Plan.left 0)=decide (s.scan.left=0) := by
    rw [Laws.eq,Laws.atZero]
    have h : index r Compacting.Plan.left=s.scan.left := s.task.left_
    rw [h]
  unfold P.visit paths Contract.spec Contract.answer visit
  simp only [Adapter.Diagram.eval,select,Compacting.Plan.whenNext,empty]
  cases ex : s.original
  · rfl
  · rename_i x
    cases e : s.scan.current
    · simp only [s.scan.empty e,decide_true,↓reduceIte]; rfl
    · rename_i y
      have nz := Nat.ne_of_gt (s.scan.live e)
      have test : Question.test r (.edit Compacting.Plan.first) := s.task.next_ok e
      have old : value r Compacting.Plan.old=y := s.task.old e
      simp only [nz,decide_false,Bool.false_eq_true,test,Option.isSome_some,↓reduceIte,done,success,
        Adapter.Diagram.eval,interpret,List.map_cons,Option.map,s.dropped e,s.loaned ex,old]; rfl
theorem placed (h : s.scan.holes>0) : value r P.placed=s.inserted.token := by
  have eq : value r (Compacting.Plan.role Compacting.Plan.set.revised Compacting.Plan.left)=(s.scan.put s.item).token :=
    s.task.update h
  simp [P.placed,P.role_,eq]; rfl
theorem filled : P.put.spec r=s.put := by
  have test : Question.test r (.edit Compacting.Plan.set)=(Compacting.Plan.set.result s.task.env).ok := rfl
  unfold P.put paths Contract.spec Contract.answer put
  simp only [Adapter.Diagram.eval,test]
  by_cases h : s.scan.holes=0
  · have no : (Compacting.Plan.set.result s.task.env).ok=false := by
      change (Mutation.Edit.refill.perform s.scan.value 0 s.item).ok=false
      simp [Scan.value,Mutation.Edit.perform,Core.Compaction.keep,Scan.cursor,h,Mutation.keep]
    rw [if_pos h,no];rfl
  · have vacancy := Nat.pos_of_ne_zero h
    rw [if_neg h,s.task.updated vacancy]
    simp only [Mutation.return_,↓reduceIte,done,success,Adapter.Diagram.eval,interpret,List.map_cons,Option.map,s.placed vacancy]
    rfl
theorem finished : Compacting.spec P.close r=s.close := by
  have val : value r (Compacting.ready Compacting.Plan.cur)=s.scan.vector := s.scan.closing
  have n : Compacting.charge P.close r=s.scan.size := s.scan.cost
  simp only [Compacting.spec,Costed.spec,n]
  simp only [P.close,paths,done,success,Contract.spec,Contract.answer,Adapter.Diagram.eval,interpret,List.map_cons,Option.map,val]
  rfl
end Slot
def visit? := Delegate.lift Slot.visit Slot.env Slot.picked
def put? := Delegate.lift Slot.put Slot.env Slot.filled
def close? [DecidableEq Instr] := Compacting.lift? P.close Slot.env Slot.close Slot.finished (fun _=>rfl)
end Transfer
end Cloning

end Vive.Core.Reference.Library.Collection
