-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Enlarge

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Arena} {x : Entry.Needle v}

theorem noRoot (g : Entry.Find.Layout p q v.projection) (b : Blank v) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (Entry.Find.input x)) m false (Entry.Find.args x 0 0 none) m := by
  apply Produces.returns
  refine Produces.start g.body (n:=10) (s:=Entry.Find.base x Bank.empty) ?_ rfl
  refine testZero (i:=v.root) (g.body.site 0) (by rw [b.root];decide) rfl ?_ (fun bad => (bad b.root).elim)
  intro _
  refine At.set (g.body.site 1) 0 rfl ?_
  refine At.set (g.body.site 2) 0 rfl ?_
  exact At.finish (g.body.site 3) (Entry.Find.args x 0 0 none) rfl ⟨rfl,rfl,rfl⟩

def handle (x : Entry.Needle v) := x.rank.map (fun i => (v.slot i).toUInt64)

private theorem lookup (g : Entry.Find.Layout p q v.projection) (state : Available v) :
    ∃ fuel a i, Returns p pol fuel (Machine.frame q (Entry.Find.input x)) m x.rank.isSome (Entry.Find.args x a i (handle x)) m := by
  rcases state.index with b|⟨_,_,_,stock⟩
  · have absent := ((Entry.Window.whole x).empty b.length.symm).1
    obtain ⟨_,run⟩ := noRoot (pol:=pol) (m:=m) (x:=x) g b
    rw [handle,absent]
    exact ⟨_,0,0,run⟩
  obtain ⟨_,a,i,hit,run,res⟩ := Entry.Find.worker (pol:=pol) (m:=m) g x stock.toPlaced.valid
  cases res with
  | absent no _ => rw [handle,no];exact ⟨_,a,i,run⟩
  | found _ _ yes => rw [handle,yes];exact ⟨_,a,i,run⟩

def asking (x : Entry.Needle v) (frame : Bank) :=
  (((atCap x frame).set 13 none).set 14 none).set 15 none

theorem probe (g : Layout p q v.projection) (state : Available v) (full_ : v.n=v.cells.size) :
    Runs p pol q m 5 (asking x) (spec x pol m) := by
  obtain ⟨_,a,i,ran⟩ := lookup (x:=x) (pol:=pol) (m:=m) g.seek state
  intro frame
  refine At.borrow (g.body.site 5) v.table rfl ?_
  refine At.borrow (g.body.site 6) v.entries rfl ?_
  let edit (s : Bank) := ((s.set 13 (reg a)).set 14 (reg i)).set 15 ((handle x).map Value.word)
  refine At.call g.links.seek (g.body.site 7) edit ran rfl (Resident.restore_three rfl) ?_
  cases eq : x.rank with
  | none =>
    refine At.endLoans (g.body.site 67) rfl ?_
    exact At.rebase (enlarge g state full_ eq) rfl
  | some j =>
    refine At.endLoans (g.body.site 66) rfl ?_
    have h : handle x=some (v.slot j).toUInt64 := by rw [handle,eq];rfl
    unfold edit
    rw [h]
    refine At.write (g.body.site 8) 16 (v.slot j).toUInt64 rfl ?_
    refine Records.inject (g.body.site 9) [.word (v.slot j).toUInt64] rfl ?_
    refine Records.pack (g.body.site 10) (Entry.Replace.original v) rfl ?_
    exact At.finish (g.body.site 11) (args x v (some (.resident (v.slot j)))) rfl ⟨_,_,rfl,rfl,.probe full_ eq⟩

end ViveProofs.Libraries.BTree.Insert
