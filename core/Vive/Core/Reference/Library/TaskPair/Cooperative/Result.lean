-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Cooperative.Signal
import Vive.Core.Reference.Library.TaskPair.Cooperative.Cause

/-! Cooperative pairs under an actual hosted schedule.
    Either return restores the original token count.
    A completed wait on a fresh flag has one sibling
    signal between the clear and set loads. -/
namespace Vive.Core.Reference.Library.TaskPair.Cooperative

open TaskGroup.Scheduled (Mark Effects)
open Cancellation (Registry put)
open Vive.Memory (Interleave)
variable {id_ a b : UInt64} {before after : Registry} {pair_ : Pair p q}

open Interleaving.CallTree (Chain Eval Waiting projectedOracle)
open Interleaving.Hosted (Driver)
variable {d : Driver σ} {load : σ → Registry} {s : Linked pair_}

def resultSlots (s : Linked pair_) (key x y : UInt64) (launched : Bool) : Slots :=
  if launched then slots s key x y else inputs_ key x y

def resultState (r : Registry) (key : UInt64) (refs : Nat) (bits x y : UInt64) (launched : Bool) :=
  if launched then states r key refs (finalBits x y bits) else r

structure Explanation (key x y bits : UInt64) (launched : Bool) (xs : List Mark) : Prop where
  refused : launched = false → xs = scope key [] key
  immediate : launched → y ≠ 0 → xs = scope key (request key (status x)) key
  trigger : launched → bits = 0 → y = 0 → x = 0 ∧ ∃ k, xs = scope key (stopped key k) key

private theorem explain (h : History s id_ a b xs tag vals) (live : before id_ = some ⟨refs,bits⟩)
    (flow : Effects m (wrap before) xs n (wrap after)) :
    n = m ∧ after = resultState before id_ refs bits a b tag ∧ vals = resultSlots s id_ a b tag ∧
      Explanation id_ a b bits tag xs := by
  cases h with
  | refused =>
    obtain ⟨_,chain,mem,ret⟩ := enclosed live (by simp [Actions]) flow
    cases chain
    exact ⟨mem,ret.trans (restore live),rfl,⟨fun _ => rfl,by simp,by simp⟩⟩
  | ran checks order =>
    obtain ⟨value,sequence,mem,ret⟩ := enclosed live (checks.merged order) flow
    rw [checks.signal sequence order] at ret
    refine ⟨mem,ret,rfl,by simp,fun _ nonzero => ?_,fun _ empty_ wait_ => ?_⟩
    · rw [checks.immediate nonzero order]
    · subst b; subst bits
      obtain ⟨started,k,when_⟩ := checks.trigger sequence order
      exact ⟨started,k,by rw [when_]⟩

structure Receipt (s : Linked pair_) (key x y : UInt64) (refs : Nat) (bits : UInt64)
    (m : Memory) (start_ : Registry) (out : Effect) (end_ : Registry) (log : List Mark) : Prop where
  history : History s key x y log out.ok (resultSlots s key x y out.ok)
  results : Prefix (resultSlots s key x y out.ok) out.slots
  flag : end_ = resultState start_ key refs bits x y out.ok
  memory : out.mem = m
  polls : Explanation key x y bits out.ok log

variable (s : Linked pair_) (given : TaskPair.Contract p (projectedOracle d load)) (live : before id_ = some ⟨refs,bits⟩)
include given live

theorem Linked.observed (tree : Eval Interleaving.CallTree.all d p policy (Machine.frame q (inputs_ id_ a b)) xs ok values)
    (chain : Chain d load policy m before xs n after) : Receipt s id_ a b refs bits m before ⟨ok,values,n⟩ after (observe.log xs) := by
  obtain ⟨result_,journal,see⟩ := s.history given.abi (tree.observe observe)
  obtain ⟨mem,flag,rfl,why⟩ := explain journal live (given.effects chain)
  exact ⟨journal,see,flag,mem,why⟩

theorem Linked.returned (source_ : Interleaving.CallTree.Returned d load p policy q (inputs_ id_ a b) m before out after) :
    ∃ xs, Receipt s id_ a b refs bits m before out after xs := by
  obtain ⟨xs,tree,chain⟩ := source_
  exact ⟨_,s.observed given live tree chain⟩

omit live in
theorem Linked.executed {root : Scheduler.Activation} (wait : Waiting d load) (live : load h id_ = some ⟨refs,bits⟩)
    (stack : root.stack = []) (frame : root.frame = Machine.frame q (inputs_ id_ a b))
    (run : Interleaving.Hosted.run d p cfg policy (.active root) (w,h) ticks admit =
      .ok (.returned (.returned ok out) grants banks,v,k)) :
    ∃ xs, Receipt s id_ a b refs bits w.memory (load h) ⟨ok,out,v.memory⟩ (load k) xs :=
  s.returned given live (Interleaving.CallTree.hosted wait stack frame run)

end Vive.Core.Reference.Library.TaskPair.Cooperative
