-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Producer.Opening
import Vive.Core.Reference.Library.Collection.Compacting.Plan
import Vive.Core.Reference.Library.Collection.Handle
import Vive.Core.Reference.Library.Collection.Laws.Iterator
import Vive.Core.Reference.Library.Collection.Replacement

/-! An offer checks both the quota and the vacant tail. A seeded
    operation lends its seed for earlier clones and moves it last.
    Cancellation and finish preserve partial progress. -/
namespace Vive.Core.Reference.Library.Collection.Producer
open Compacting.Plan (buf vector item seed edit left)
open Adapter (Diagram)
open Sequence (revised decided)

def op (clone : Bool) (c : Term) (n : Scalar) := if clone then tuple [c,seed,bits n] else tuple [c,bits n]
def current := object "collection"
def finish := Handle.transfer (op false current left) current
def cancel : Contract :=
  ⟨[op true current left,none,none],success [none,current,seed]⟩
def borrow : Contract :=
  let loan := (op true current left).ref
  let args := [some loan,none]
  ⟨args,.branch (.cmp .lt 1 left) (success [loan,seed.ref]) (refuse args)⟩
def put (clone : Bool) : Contract :=
  let args := [some (op clone buf left), some item,none]
  let added := edit .push buf 0 item
  let need := left-1
  let err := refuse args
  let yes := success [op clone added.revised need,none,bits need]
  let attempt := .branch (.edit added) yes err
  ⟨args,if clone then .branch (.cmp .lt 1 left) attempt err else .branch (.cmp .eq left 0) err attempt⟩
def last : Contract :=
  let args := [some (op true buf left),none]
  let added := edit .push buf 0 seed
  let err := refuse args
  ⟨args,.branch (.cmp .eq left 1) (.branch (.edit added) (success [none,added.revised]) err) err⟩

def held (r : Input) := (r.store vector).1
def residents (r : Input) := (r.store vector).2
def remaining (r : Input) := r.scalar "left"
def owner (r : Input) := Value.buffer (held r) (residents r)

def offer (clone : Bool) (r : Input) : Adapter.Call :=
  let n := remaining r
  let offered := r.object "item"
  let state := fun v left => Opening.role clone v (r.object "seed") left
  let args := #[some (state (owner r) n),some offered,none]
  if (if clone then 1 < n else n ≠ 0) ∧ (residents r).size < held r then
    let pushed := Value.buffer (held r) ((residents r).push offered)
    ⟨args,r.mem,r.policy,0,true,#[some (state pushed (n-1)),none,word (n-1)],r.mem⟩
  else ⟨args,r.mem,r.policy,0,false,args,r.mem⟩

def takeLast (r : Input) : Adapter.Call :=
  let n := remaining r
  let original := r.object "seed"
  let args := #[some (Opening.role true (owner r) original n),none]
  if n=1 ∧ (residents r).size < held r then
    let pushed := Value.buffer (held r) ((residents r).push original)
    ⟨args,r.mem,r.policy,0,true,#[none,some pushed],r.mem⟩
  else ⟨args,r.mem,r.policy,0,false,args,r.mem⟩

private theorem pushed (r : Input) (tag : String) :
    (edit .push buf 0 (object tag)).result r =
      if (residents r).size < held r then
        Mutation.return_ (.buffer (held r) ((residents r).push (r.object tag)))
      else Mutation.keep (owner r) := by
  change Mutation.Edit.push.perform (owner r) 0 (r.object tag) = _
  by_cases h : (residents r).size < held r
  · simp [owner,Mutation.Edit.perform,h,Nat.not_le.mpr h]
  · simp [owner,Mutation.Edit.perform,h,Nat.le_of_not_gt h]

private theorem role_exact (r : Input) (clone : Bool) (t : Term) (n : Scalar) :
    value r (op clone t n) = Opening.role clone (value r t) (r.object "seed") (evaluate r n) := by
  cases clone <;> simp [op,Opening.role] <;> rfl
private theorem count (r : Input) : evaluate r left = remaining r := rfl

theorem last_exact (r : Input) : last.spec r = takeLast r := by
  have eq : Question.test r (.cmp .eq left 1) = decide (remaining r = 1) := rfl
  by_cases h : remaining r = 1 <;> by_cases room : (residents r).size < held r <;>
    simp [last,takeLast,Contract.spec,Contract.answer,Diagram.eval,eq,decided,revised,role_exact,count,seed,pushed,
      Mutation.return_,Mutation.keep,h,room,success,refuse,interpret] <;> rfl

theorem put_exact (clone : Bool) (r : Input) : (put clone).spec r = offer clone r := by
  have eq : Question.test r (.cmp .eq left 0) = decide (remaining r = 0) := rfl
  have lt : Question.test r (.cmp .lt 1 left) = decide (1 < remaining r) := rfl
  have unit : evaluate r 1=1 := rfl
  have dest : value r buf = owner r := rfl
  have input : value r (object "item")=r.object "item" := rfl
  cases clone
  case' false => by_cases h : remaining r = 0
  case' true => by_cases h : 1 < remaining r
  all_goals
    by_cases room : (residents r).size < held r <;>
      simp [put,offer,Contract.spec,Contract.answer,Diagram.eval,eq,lt,decided,revised,
        role_exact,count,unit,item,dest,input,pushed,Mutation.return_,Mutation.keep,h,room,success,refuse,interpret]

def token (r : Input) (seeded : Bool) := Opening.role seeded (r.object "collection") (r.object "seed") (remaining r)
def finishWith (seeded : Bool) (r : Input) : Adapter.Call :=
  let input := #[some (token r seeded),none]
  let out := #[none,some (r.object "collection")]
  ⟨if seeded then input.push none else input,r.mem,r.policy,0,true,
    if seeded then out.push (r.object "seed") else out,r.mem⟩

theorem finish_exact (r : Input) : finish.spec r = finishWith false r := rfl
theorem cancel_exact (r : Input) : cancel.spec r = finishWith true r := rfl

def seedLoan (r : Input) : Adapter.Call :=
  let owner := some (Value.reference (token r true))
  let input := #[owner,none]
  if 1 < remaining r then ⟨input,r.mem,r.policy,0,true,#[owner,some (.reference (r.object "seed"))],r.mem⟩
  else ⟨input,r.mem,r.policy,0,false,input,r.mem⟩

theorem borrow_exact (r : Input) : borrow.spec r = seedLoan r := by
  have lt : Question.test r (.cmp .lt 1 Compacting.Plan.left) = decide (1 < remaining r) := rfl
  by_cases extra : 1 < remaining r <;>
    simp only [borrow,seedLoan,Contract.spec,Contract.answer,Adapter.Diagram.eval,lt,extra,decide_true,decide_false,
      Bool.false_eq_true,↓reduceIte] <;> rfl

end Vive.Core.Reference.Library.Collection.Producer
