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

private theorem transfer {t : Trees} (eq : t.holds w i 0 ↔ t.holds w j 0) (same : c.path.Same d.path)
    (h : post t w j d m ok xs last_) : post t w i c m ok xs last_ := by
  obtain ⟨k,yes,done_,vals,mem,spec⟩ := h
  exact ⟨k,yes,done_,vals,mem.trans (sameRetire same),spec.trans eq.symm⟩

theorem loop (t : Trees) (g : Layout p q t.a.projection) (w : Bool) (i : Nat) (c : Tape) (h : Prepared t.a 0 c i)
    (s : Bank) : At p pol q 9 2 m (slot t w i i c s) (post t w i c m) := by
  refine testZero (g.body.site 2) (left_fit t.a i) rfl ?_ ?_
  · intro zero_
    refine At.set (g.body.site 12) 1 rfl ?_
    refine dropPath (g.body.site 13) t.a i c rfl ?_
    exact At.finish (g.body.site 14) (args t w i (some true)) rfl
      ⟨i,true,rfl,rfl,rfl,fun _ => Trees.empty (spent_of zero_),fun _ => rfl⟩
  intro pos
  have lt := live_of pos
  refine read g h lt ?_
  intro yes d hit next_ same u
  refine At.branch (g.body.site 6) (yes=w) (by cases yes <;> cases w <;> rfl) ?_ ?_
  · intro expected
    have eq : t.holds w i 0 ↔ t.holds w (i+1) 0 := by rw [Trees.cons lt,←hit,expected];simp
    refine At.bin (g.body.site 10) (decrement lt) rfl (At.jump (g.body.site 11) ?_)
    have more (bank : Bank) : At p pol q 9 2 m (slot t w (i+1) (i+1) d bank) (post t w i c m) :=
      (loop t g w (i+1) d next_ bank).weaken fun _ _ _ => transfer eq same
    exact At.rebase more rfl
  · intro ne
    have no : ¬ t.holds w i 0 := by
      intro holds
      have claim := hit.trans (holds i (Nat.le_refl _) lt)
      cases yes <;> cases w <;> contradiction
    refine At.set (g.body.site 7) 0 rfl ?_
    refine dropPath (g.body.site 8) t.a (i+1) d rfl ?_
    exact At.finish (g.body.site 9) (args t w i (some false)) rfl
      ⟨i,false,rfl,rfl,sameRetire same,by simp [answer,no]⟩
termination_by t.a.n-i

def spec (t : Trees) (pol : RunPolicy) (w : Bool) (m : Memory) : Post :=
  fun ok vals mem => ∃ i r, ok = r.isSome ∧ vals = args t w i r ∧ decided (t.holds w 0 0) r ∧ Bill pol m [firstWidth t] ok mem

theorem worker (t : Trees) (g : Layout p q t.a.projection) (w : Bool) :
    ∃ cost i r mem, Returns p pol cost (Machine.frame q (args t w 0 none)) m r.isSome (args t w i r) mem ∧
      decided (t.holds w 0 0) r ∧ Bill pol m [firstWidth t] r.isSome mem := by
  obtain ⟨_,out,mid,ran,got⟩ := Cursor.Open.start (pol:=pol) (m:=m) g.start_Job t.a 0 t.left
  have proof : Produces p pol (Machine.frame q (args t w 0 none)) m (spec t pol w m) := by
    refine Produces.start g.body (n:=9) (s:=base t w 0 Bank.empty) ?_ rfl
    refine At.set (g.body.site 0) 0 rfl ?_
    refine At.call g.start_ (g.body.site 1) (·.set 5 (out.map (path t.a 0))) ran rfl
      (restore_set rfl) ?_
    cases out with
    | none =>
      exact At.finish (g.body.site 16) (args t w 0 none) rfl ⟨0,none,rfl,rfl,decided_none,.denied (Range.rejected got)⟩
    | some c =>
      have route (b : Bank) : At p pol q 9 2 mid (slot t w 0 0 c b) (spec t pol w m) :=
        (loop t g w 0 c got.next b).weaken fun _ _ _ ⟨i,r,done_,vals,final_,res⟩ =>
          ⟨i,some r,done_,vals,decided_some res,by rw [done_,final_];exact Bill.take got .done⟩
      exact At.rebase route rfl
  obtain ⟨cost,_,_,mem,run_,i,r,rfl,rfl,spec⟩ := proof
  exact ⟨cost,i,r,mem,run_,spec⟩

end Probe

end Relations

end ViveProofs.Libraries.BTree
