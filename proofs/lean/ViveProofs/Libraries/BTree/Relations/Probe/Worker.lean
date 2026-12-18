-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Probe.Read

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal Scan

namespace Probe

open Resident.Stable.Scratch (retire)

def post (t : Trees) (w : Bool) (i : Nat) (d : Tape) (m : Memory) : Post :=
  fun ok out mem => ∃ r, ok = true ∧ out = args t w (some r) ∧ mem = retire d.path m ∧ answer (t.holds w i 0) r

theorem loop (t : Trees) (g : Layout p q t.a.projection) (w : Bool) (i : Nat) (c : Tape) (h : Prepared t.a 0 c i)
    (s : Bank) : At p pol q 9 2 m (slot t w i c s) (post t w i c m) := by
  by_cases done_ : t.a.n ≤ i
  · obtain ⟨_,end_⟩ := Read.finished (m:=m) (pol:=pol) g.read_Job h done_
    refine At.call g.read_ (g.body.site 2) (·.set 5 none) end_ rfl (restore_set rfl) ?_
    refine At.write (g.body.site 11) 3 1 rfl ?_
    refine dropPath (g.body.site 12) t.a i c rfl ?_
    exact At.finish (g.body.site 13) (args t w (some true)) rfl
      ⟨true,rfl,rfl,rfl,fun _ => Trees.empty done_,fun _ => rfl⟩
  have lt := Nat.lt_of_not_ge done_
  refine read g h lt ?_
  intro yes d hit next_ same u
  refine At.write (g.body.site 5) 7 (number yes) rfl ?_
  refine At.branch (g.body.site 6) (yes=w) (by cases yes <;> cases w <;> rfl) ?_ ?_
  · intro expected
    have eq : t.holds w i 0 ↔ t.holds w (i+1) 0 := by rw [Trees.cons lt,←hit,expected];simp
    refine At.jump (g.body.site 10) ?_
    have more (bank : Bank) : At p pol q 9 2 m (slot t w (i+1) d bank) (post t w i c m) :=
      (loop t g w (i+1) d next_ bank).weaken fun _ _ _ ⟨r,ok,vals,mem,spec⟩ =>
        ⟨r,ok,vals,mem.trans (sameRetire same),spec.trans eq.symm⟩
    exact At.rebase more rfl
  · intro ne
    have no : ¬ t.holds w i 0 := by
      intro holds
      have claim := hit.trans (holds i (Nat.le_refl _) lt)
      cases yes <;> cases w <;> contradiction
    refine At.write (g.body.site 7) 3 0 rfl ?_
    refine dropPath (g.body.site 8) t.a (i+1) d rfl ?_
    exact At.finish (g.body.site 9) (args t w (some false)) rfl
      ⟨false,rfl,rfl,sameRetire same,by simp [answer,no]⟩
termination_by t.a.n-i

theorem worker (t : Trees) (g : Layout p q t.a.projection) (w : Bool) :
    Scan.Result p pol q m t w [firstWidth t] := by
  obtain ⟨_,out,mid,ran,got⟩ := Cursor.Open.start (pol:=pol) (m:=m) g.start_Job t.a 0 t.left
  apply Scan.result
  refine Produces.start g.body (n:=9) (s:=base t w Bank.empty) ?_ rfl
  refine At.set (g.body.site 0) 0 rfl ?_
  refine At.call g.start_ (g.body.site 1) (·.set 4 (out.map (path t.a 0))) ran rfl (restore_set rfl) ?_
  cases out with
  | none =>
    exact At.finish (g.body.site 14) (args t w none) rfl ⟨none,rfl,rfl,decided_none,.denied (Range.rejected got)⟩
  | some c =>
    have route (b : Bank) : At p pol q 9 2 mid (slot t w 0 c b) (spec t pol w m [firstWidth t]) :=
      (loop t g w 0 c got.next b).weaken fun _ _ _ ⟨r,ok,vals,final_,res⟩ =>
        ⟨some r,ok,vals,decided_some res,by rw [ok,final_];exact Bill.take got .done⟩
    exact At.rebase route rfl

end Probe

end Relations

end ViveProofs.Libraries.BTree
