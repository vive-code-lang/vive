-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Probe.Read

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Probe

open Resident.Stable.Scratch (retire)

def post (t : Trees) (w : Bool) (i : Nat) (d : Tape) (m : Memory) : Post :=
  fun ok out mem => ∃ j r, ok = true ∧ out = args t w j (some r) ∧ mem = retire d.path m ∧ answer (t.holds w i 0) r

private theorem finish (g : Layout p q t.a.projection) (val : Bool) (claim : answer (t.holds w i 0) val)
    (s : Bank) : At p pol q 10 14 m ((slot t w i j d s).put 4 (number val)) (post t w i d m) := by
  refine dropPath (g.body.site 14) t.a j d rfl ?_
  exact At.finish (g.body.site 15) (args t w i (some val)) rfl ⟨i,val,rfl,rfl,rfl,claim⟩

private theorem transfer {t : Trees} (eq : t.holds w i 0 ↔ t.holds w j 0) (same : c.path.Same d.path)
    (h : post t w j d m ok xs last_) : post t w i c m ok xs last_ := by
  obtain ⟨k,yes,done_,vals,mem,spec⟩ := h
  exact ⟨k,yes,done_,vals,mem.trans (sameRetire same),spec.trans eq.symm⟩

theorem loop (t : Trees) (g : Layout p q t.a.projection) (w : Bool) (i : Nat) (c : Tape) (h : Prepared t.a 0 c i)
    (s : Bank) : At p pol q 10 2 m (slot t w i i c s) (post t w i c m) := by
  refine testZero (g.body.site 2) (left_fit t.a i) rfl ?_ ?_
  · intro zero_
    refine At.write (g.body.site 13) 4 1 rfl ?_
    exact finish g true ⟨fun _ => Trees.empty (spent_of zero_),fun _ => rfl⟩ s
  intro pos
  have lt := live_of pos
  refine read g h lt ?_
  intro yes d hit next_ same u
  refine At.branch (g.body.site 8) (yes=w) (by cases yes <;> cases w <;> rfl) ?_ ?_
  · intro expected
    have eq : t.holds w i 0 ↔ t.holds w (i+1) 0 := by rw [Trees.cons lt,←hit,expected];simp
    refine At.compute (g.body.site 9) 2 (decrement lt) rfl (At.jump (g.body.site 10) ?_)
    have more (bank : Bank) : At p pol q 10 2 m (slot t w (i+1) (i+1) d bank) (post t w i c m) :=
      (loop t g w (i+1) d next_ bank).weaken fun _ _ _ => transfer eq same
    exact At.rebase more rfl
  · intro ne
    have no : ¬ t.holds w i 0 := by
      intro holds
      have claim := hit.trans (holds i (Nat.le_refl _) lt)
      cases yes <;> cases w <;> contradiction
    refine At.write (g.body.site 11) 4 0 rfl (At.jump (g.body.site 12) ?_)
    have done_ (bank : Bank) : At p pol q 10 14 m ((slot t w i (i+1) d bank).put 4 0) (post t w i c m) :=
      (finish g false (by simp [answer,no]) bank).weaken fun _ _ _ => transfer Iff.rfl same
    exact At.rebase done_ rfl
termination_by t.a.n-i

def spec (t : Trees) (pol : RunPolicy) (w : Bool) (m : Memory) : Post :=
  fun ok vals mem => ∃ i r, ok = r.isSome ∧ vals = args t w i r ∧ decided (t.holds w 0 0) r ∧ Bill pol m [firstWidth t] ok mem

theorem worker (t : Trees) (g : Layout p q t.a.projection) (w : Bool) :
    ∃ cost i r mem, Returns p pol cost (Machine.frame q (args t w 0 none)) m r.isSome (args t w i r) mem ∧
      decided (t.holds w 0 0) r ∧ Bill pol m [firstWidth t] r.isSome mem := by
  obtain ⟨_,out,mid,ran,got⟩ := Cursor.Open.start (pol:=pol) (m:=m) g.start_Job t.a 0 t.left
  have proof : Produces p pol (Machine.frame q (args t w 0 none)) m (spec t pol w m) := by
    refine Produces.start g.body (n:=10) (s:=base t w 0 Bank.empty) ?_ rfl
    refine At.write (g.body.site 0) 8 0 rfl ?_
    refine At.call g.start_ (g.body.site 1) (·.set 5 (out.map (path t.a 0))) ran rfl (by exact Nat.le_refl 3)
      (restore_set (by simp) rfl) ?_
    cases out with
    | none =>
      exact At.finish (g.body.site 17) (args t w 0 none) rfl ⟨0,none,rfl,rfl,decided_none,.denied (Range.rejected got)⟩
    | some c =>
      have route (b : Bank) : At p pol q 10 2 mid (slot t w 0 0 c b) (spec t pol w m) :=
        (loop t g w 0 c got.next b).weaken fun _ _ _ ⟨i,r,done_,vals,final_,res⟩ =>
          ⟨i,some r,done_,vals,decided_some res,by rw [done_,final_];exact Bill.take got .done⟩
      exact At.rebase route rfl
  obtain ⟨cost,_,_,mem,run_,i,r,rfl,rfl,spec⟩ := proof
  exact ⟨cost,i,r,mem,run_,spec⟩

end Probe

end Relations

end ViveProofs.Libraries.BTree
