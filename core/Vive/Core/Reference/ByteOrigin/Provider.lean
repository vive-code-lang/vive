-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Calls

namespace Vive.Core.Reference.ByteOrigin
open Interleaving.Hosted (SameSlots)
variable {p : Checked} {q : CheckedProc} {args out : Slots} {i : Nat} {v : ByteView}

private theorem detachedOutput (ok : native p q) (leaf : q.decl.nativeLeaf = some provider)
    (slot : q.decl.args[i]? = some arg) (vacant : arg.live = false) (promised : q.decl.liveOnExit flag arg) :
    detached p.records (FrameOccupancy.Composition.layout p.records arg.ty) := by
  simp only [native,leaf,Option.isNone_some,Bool.false_or] at ok
  have check := List.all_eq_true.mp ok _ (List.mem_of_getElem? slot)
  cases flag <;> simp [vacant,promised] at check <;> exact check

theorem Body.nativeResult (plan : Body p q) (leaf : q.decl.nativeLeaf = some provider)
    (answer : Provider.Contract (Provider.stored p.records) q.decl args m effect) :
    Returned p q args effect.slots := by
  obtain ⟨staged,typed,pub⟩ := answer.frame
  intro i bound v actual
  have slot := getElem?_pos q.decl.args i bound
  cases acc : q.decl.liveOnExit effect.ok q.decl.args[i]
  · rw [pub,Provider.commit_at slot,acc] at actual
    obtain ⟨_,bad,_⟩ := actual; contradiction
  cases was : q.decl.args[i].live
  · obtain ⟨x,found,shape⟩ := typed.output (inputs := args) slot was acc
    rw [pub,found] at actual
    exact (excludes shape (detachedOutput plan.1 leaf slot was acc) actual.spec).elim
  · rw [pub,Provider.commit_at slot,acc,was] at actual
    exact ⟨.arg i,gives_self q bound,Derived.same actual⟩

structure Plan (p : Checked) : Prop where
  borrow : Covers p
  octets : OctetLifetime.Covers p

def Answer (p : Checked) (q : CheckedProc) (args : Slots) (m : Memory) (effect : Effect) :=
  OctetLifetime.Response q args m effect ∧ Returned p q args effect.slots

theorem Plan.answer (plan : Plan p) (found : p.findProc? name = some q) (leaf : q.decl.nativeLeaf = some provider)
    (arity : args.size = q.decl.args.length) (answer : Provider.Contract (Provider.stored p.records) q.decl args m effect) :
    Answer p q args m effect :=
  ⟨.ofContract (plan.octets.body found) leaf arity answer,(plan.borrow.body found).nativeResult leaf answer⟩

end Vive.Core.Reference.ByteOrigin
