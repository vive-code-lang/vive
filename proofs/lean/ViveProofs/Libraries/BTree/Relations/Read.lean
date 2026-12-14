-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Cost
import ViveProofs.Libraries.BTree.Entry.Has
import ViveProofs.Libraries.BTree.Cursor.Next

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Read

def code (next : String) : List Instr :=
  [.step (.call next [] [0, 1, 3] []) 1 3,
   .step (.borrow 2 3 ⟨true,[0]⟩) 4 4,
   .ret true,
   .ret false,
   .step (.endLoans [3]) 2 2]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 1 (Cursor.Next.Layout p)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := delegate p q 0 code 1 (Cursor.Next.inspect p)

theorem forward {v : Arena} (lt : i < v.n) : visit v 0 i = some i := by simp [visit,lt]
theorem moved {v : Arena} (lt : i < v.n) : after v 0 i = i+1 := by simp [after,forward lt,past]

theorem worker (g : Layout p q) (ok : Prepared v 0 s i) (active : i < v.n) :
    ∃ cost t, Returns p pol cost (Machine.frame q (Cursor.args v 0 i s none)) m true
      (Cursor.args v 0 (i+1) t (ref (v.key i))) m ∧ Prepared v 0 t (i+1) ∧ s.path.Same t.path := by
  obtain ⟨_,t,run_,ready,same,_⟩ := Cursor.Next.worker (m:=m) (pol:=pol) g.inner v 0 i s ok
  rw [moved active] at run_ ready
  simp only [Cursor.output,binding,forward active,Option.map_some,Option.isSome_some] at run_
  let u := path v (i+1) t
  have proof : ∃ cost, Returns p pol cost (Machine.frame q (Cursor.args v 0 i s none)) m true
      (Cursor.args v 0 (i+1) t (ref (v.key i))) m := by
    apply Produces.returns
    refine Produces.start g.body (n:=4) (s:=Cursor.state v 0 i s) ?_ rfl
    refine At.call g.target (g.body.site 0) (fun b => (b.set 1 (some u)).set 3 (ref (v.pair i))) run_ rfl
      (restore_pair rfl) ?_
    refine At.borrow (g.body.site 1) (v.key i) rfl ?_
    refine At.clear (g.body.site 4) 3 rfl ?_
    exact At.finish (g.body.site 2) (Cursor.args v 0 (i+1) t (ref (v.key i))) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,ran⟩ := proof
  exact ⟨cost,t,ran,ready,same⟩

theorem finished (g : Layout p q) (ready : Prepared v 0 s i) (done_ : v.n ≤ i) :
    ∃ cost, Returns p pol cost (Machine.frame q (Cursor.args v 0 i s none)) m false
      (Cursor.args v 0 i s none) m := by
  have end_ : visit v 0 i = none := by simp [visit,Nat.not_lt.mpr done_]
  obtain ⟨_,_,ran,_,_,keep⟩ := Cursor.Next.worker (m:=m) (pol:=pol) g.inner v 0 i s ready
  rw [keep end_,show after v 0 i = i by simp [after,end_]] at ran
  simp only [Cursor.output,binding,end_,Option.map_none,Option.isSome_none] at ran
  apply Produces.returns
  refine Produces.start g.body (n:=4) (s:=Cursor.state v 0 i s) ?_ rfl
  refine At.call g.target (g.body.site 0) (·.set 3 none) ran rfl (restore_set rfl) ?_
  exact At.finish (g.body.site 3) (Cursor.args v 0 i s none) rfl ⟨rfl,rfl,rfl⟩

theorem match_ (t : Trees) (live : t.leftIn i) :
    ∃ q : Entry.Needle t.b, q.needle = t.a.key i ∧ (q.rank.isSome = true ↔ t.appears i 0) := by
  obtain ⟨q,eq⟩ := Entry.Needle.chosen t.b (t.a.key i) (by rw [←t.order];exact t.a.valid i live)
  refine ⟨q,eq,?_,?_⟩
  · intro h
    obtain ⟨j,e⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨low,yes⟩ := (q.exact_ j).mp e
    rw [eq] at yes
    exact ⟨j,Nat.zero_le _,low,Trees.flip_tied.mp yes⟩
  · rintro ⟨j,_,low,yes⟩
    have h : q.rank = some j := (q.exact_ j).mpr ⟨low,by rw [eq];exact Trees.flip_tied.mpr yes⟩
    rw [h]; rfl

theorem membership (t : Trees) (g : Entry.Has.Layout p q t.a.projection) (live : t.leftIn i) :
    ∃ cost yes, Returns p pol cost (Machine.frame q (GetPair.args t.b (t.a.key i) none)) m true
      (GetPair.args t.b (t.a.key i) (word (number yes))) m ∧ (yes = true ↔ t.appears i 0) := by
  obtain ⟨needle,eq,hit⟩ := match_ t live
  have w : Entry.Has.Layout p q t.b.projection := t.order ▸ g
  obtain ⟨cost,ran⟩ := Entry.Has.worker (m:=m) (pol:=pol) w needle (checked t.right)
  rw [←eq]
  exact ⟨cost,needle.rank.isSome,ran,hit⟩

end Read

end Relations

end ViveProofs.Libraries.BTree
