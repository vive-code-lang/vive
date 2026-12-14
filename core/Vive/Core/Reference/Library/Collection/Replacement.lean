-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Laws.Sequence

/-! A copied read retains each resident. The two replacing calls have
    the same indexed effect and distinct places for the displaced item. -/
namespace Vive.Core.Reference.Library.Collection.Sequence
open Laws
open Adapter (Diagram Call)

def copyAt : Contract :=
  readOnly [root buffer,bits pos] 1 (.branch (.has buffer pos) (yes [element buffer pos]) no)

theorem copyAt_exact (r : Input) :
    copyAt.spec r = observed r [root buffer,bits pos] 1 ((buffer.get r (index r pos)).map (fun v => [v])) := by
  unfold copyAt
  rw [read]
  have val : value r (element buffer pos) = (buffer.get r (index r pos)).getD default := rfl
  cases h : buffer.get r (index r pos) <;> simp [Diagram.eval,h,yes,no,val]

private def put (item : Term) : Mutation.Request := ⟨.replace,.source buffer,pos,capture item⟩

def exchange (item : Term) (fresh : Bool) : Contract :=
  let req := put item
  let args := fill [store buffer,bits pos,item] ++ if fresh then [none] else []
  let out := fill ([req.revised,bits pos] ++ if fresh then [item,req.removed] else [req.removed])
  ⟨args,.branch (.edit req) (success out) (refuse args)⟩

/-- Refusal preserves the input slots. Success changes exactly one element,
    retains capacity and memory, and returns the old value. -/
def displaced (r : Input) (item : Term) (fresh : Bool) : Call :=
  let xs := (r.store buffer).2
  let i := index r pos
  let at_ := Value.word (r.scalar "index")
  let x := value r item
  let owner := Value.buffer (r.store buffer).1
  let base := #[some (owner xs),some at_,some x]
  let before := if fresh then base.push none else base
  if h : i < xs.size then
    let result := #[some (owner (xs.set i x)),some at_]
    let out := if fresh then result.push x else result
    ⟨before,r.mem,r.policy,0,true,out.push xs[i],r.mem⟩
  else ⟨before,r.mem,r.policy,0,false,before,r.mem⟩

private theorem put_exact (r : Input) (item : Term) :
    (put item).result r =
      let xs := (r.store buffer).2
      let i := index r pos
      let owner := Value.buffer (r.store buffer).1
      if h : i < xs.size then Mutation.return_ (owner (xs.set i (value r item))) xs[i]
      else Mutation.keep (owner xs) := by
  simp only [put,Mutation.Request.result,captured]
  change Mutation.Edit.replace.perform (.buffer _ _) _ _ = _
  by_cases h : index r pos < (r.store buffer).2.size <;> simp [Mutation.Edit.perform,IndexedBuffer.exchange,h]

theorem revised (r : Input) (q : Mutation.Request) : value r q.revised = (q.result r).table := rfl
theorem removed (r : Input) (q : Mutation.Request) : value r q.removed = (q.result r).item := rfl
theorem decided (r : Input) (q : Mutation.Request) : Question.test r (.edit q) = (q.result r).ok := rfl

theorem exchange_exact (r : Input) (item : Term) (fresh : Bool) :
    (exchange item fresh).spec r = displaced r item fresh := by
  cases fresh <;> by_cases h : index r pos < (r.store buffer).2.size <;>
    simp [Contract.spec,Contract.answer,exchange,displaced,Diagram.eval,decided,revised,removed,put_exact,
      Mutation.return_,Mutation.keep,h,success,refuse,interpret,fill] <;> exact ⟨rfl,rfl⟩

end Vive.Core.Reference.Library.Collection.Sequence
