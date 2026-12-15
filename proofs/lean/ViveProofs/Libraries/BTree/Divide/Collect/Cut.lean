-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Pieces
import ViveProofs.Libraries.BTree.Pop.Code

namespace ViveProofs.Libraries.BTree.Divide.Collect

open Vive.Core Reference Pages
open Resident.Stable (Indices)
variable {v u : Arena}

def rest (v : Arena) (back : Bool) (i : Nat) : Slice v :=
  ⟨if back then 0 else min i v.n,v.n-i,by split <;> omega⟩

theorem whole (a : Insert.Available v) (b : Bool) : (rest v b 0).Kept v := by
  have start : (rest v b 0).start=0 := by simp [rest]
  exact ⟨⟨rfl,rfl,by simp [start],by simp [start]⟩,by simp [start],.refl _,.refl _,rfl,rfl,a⟩

theorem remainder (x : Entry.Needle v) : rest v (high x) (moving x).n=staying x := by
  have h := x.cut.1
  unfold rest moving staying side portion
  cases high x <;> simp [Nat.min_eq_left h,Nat.sub_sub_self h]

theorem pair (x : Entry.Needle v) (s : (rest v (high x) i).Kept u) (low : i<(moving x).n) :
    u.pair (Pop.rank (high x) u)=v.pair ((moving x).start+(moving x).pos (high x) i) := by
  have max_ := (moving x).last
  have len : u.n=v.n-i := s.length
  have live : Pop.rank (high x) u<(rest v (high x) i).n := by
    change _<v.n-i
    unfold Pop.rank
    split <;> omega
  have idx : (rest v (high x) i).start+Pop.rank (high x) u=(moving x).start+(moving x).pos (high x) i := by
    have cut := x.cut.1
    unfold moving side portion at low
    unfold rest Pop.rank Slice.pos moving side portion
    cases e : high x <;> simp [e] at low ⊢ <;> omega
  simp only [Store.pair,s.key _ live,s.value _ live,idx]

theorem step (s : (rest v b i).Kept u) (t : Taken u w (Pop.rank b u)) :
    (rest v b (i+1)).Kept w := by
  have n : u.n=v.n-i := s.length
  have count : w.n=u.n-1 := by rw [t.store];rfl
  have shift (j : Nat) (live : j<(rest v b (i+1)).n) :
      Store.skip (Pop.rank b u) j<(rest v b i).n ∧
      (rest v b i).start+Store.skip (Pop.rank b u) j=(rest v b (i+1)).start+j := by
    change j<v.n-(i+1) at live
    unfold Store.skip Pop.rank rest
    cases b <;> simp [show j<u.n-1 by omega] <;> omega
  obtain ⟨_,_,_,_,_,_,_,_,change⟩ := t.pages
  have links : u.links.Same w.links := by rw [t.links];exact ⟨rfl,Indices.size_write⟩
  have cap : w.cells.size=u.cells.size := by simp [t.store,Store.erase]
  refine ⟨⟨by rw [t.store];exact s.order,by change w.n=v.n-(i+1);omega,?_,?_⟩,?_,
    s.nodes.trans change.edit.toSame,s.links.trans links,cap.trans s.cells,t.top.trans s.top,s.ready.taken t⟩
  · intro j live
    rw [t.store,←(shift j live).2];exact s.key _ (shift j live).1
  · intro j live
    rw [t.store,←(shift j live).2];exact s.value _ (shift j live).1
  intro j live
  rw [t.store,←(shift j live).2];exact s.slot _ (shift j live).1

end ViveProofs.Libraries.BTree.Divide.Collect
