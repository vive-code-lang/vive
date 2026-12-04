-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Join.Process

/-!
# Realizing any worker schedule with explicit joins

Before a successful join return, issue the join if its caller
has not already done so. The wait may instead have been issued
earlier while the child was still running. Projection and
realization agree at each worker-effect budget.
-/
namespace Vive.C.Service.Body.Scheduling.Threads.Join

open Starting (Decisions)

theorem allow (has : ∀ h l r, e.action = .retire h l r → h.parallel → (book e.path).waiting = some h) :
    Allowed book e := by
  intro p
  unfold Event.use
  split
  · rename_i valid
    cases op : e.action <;> try trivial
    exact fun full => by
      have eq := valid.resolve_right (by simp [op,Action.fatal])
      subst p
      exact has _ _ _ op full
  · trivial

theorem Process.issue (old : Process defs cfg main pick k s book) (good : Proper book s) (can : CanCall (atPath s p) lease) :
    ∃ next_, Process defs cfg main pick k s next_ ∧ (next_ p).waiting = some lease := by
  cases taken : (book p).waiting with
  | none => exact ⟨_,.call old can taken,by simp [request,Slot.invoke]⟩
  | some h =>
    have own := (good _ _ taken).owner
    exact ⟨book,old,taken.trans (own.symm.trans can.owner)⟩

theorem Process.ready (old : Process defs cfg main pick k s book) (good : Proper book s) (rule : Follows defs s e t) :
    ∃ next_, Process defs cfg main pick k s next_ ∧ Allowed next_ e := by
  by_cases wait : ∃ h l r, e.action = .retire h l r ∧ h.parallel
  · obtain ⟨h,l,r,action,parallel⟩ := wait
    have valid := rule.leases e.path
    simp only [Event.use,true_or,if_true,action,Action.valid] at valid
    have can : CanCall (atPath s e.path) h := by rw [valid.1]; exact ⟨rfl,parallel,rfl⟩
    obtain ⟨b,run,taken⟩ := old.issue good can
    refine ⟨b,run,allow (fun a x y same _ => ?_)⟩
    have key := (Action.retire.inj (action.symm.trans same)).1
    cases key
    exact taken
  · exact ⟨book,old,allow (fun a x y join_ ok => (wait ⟨a,x,y,join_,ok⟩).elim)⟩

theorem realize (h : Examined defs cfg main (monitor defs) n .effect .either) (pick : Decisions) (k : Nat) :
    ∃ s book, Process defs cfg main pick k s book := by
  induction k with
  | zero =>
    obtain ⟨_,init,_⟩ := h
    exact ⟨_,_,.boot init⟩
  | succ k ih =>
    obtain ⟨s,book,tr⟩ := ih
    cases done_ : s.1.stopped
    · obtain ⟨_,at_,ok⟩ := h.throughout (packed ∘ pick) k
      rw [Starting.encoded,tr.projects] at at_
      cases Option.some.inj at_
      obtain ⟨z,next_,_⟩ := ok.tick (packed (pick k))
      simp only [unpack] at next_
      have rule := rules h _ _ _ tr.projects done_ next_
      obtain ⟨_,tr',ready⟩ := tr.ready (tr.proper (rules h)) rule
      exact ⟨z,_,.effect tr' done_ next_ ready⟩
    · exact ⟨_,_,.stopped tr done_⟩

theorem exact_ (h : Examined defs cfg main (monitor defs) n .effect .either) :
    (∃ book, Process defs cfg main pick k s book) ↔ Starting.run defs cfg main pick k = some s := by
  constructor
  · rintro ⟨_,tr⟩; exact tr.projects
  · intro seen
    obtain ⟨t,b,tr⟩ := realize h pick k
    cases Option.some.inj (tr.projects.symm.trans seen)
    exact ⟨b,tr⟩

end Vive.C.Service.Body.Scheduling.Threads.Join
