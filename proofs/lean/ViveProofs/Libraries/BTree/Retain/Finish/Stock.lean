-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Finish.Model
import ViveProofs.Libraries.BTree.Retain.Holes
import ViveProofs.Libraries.BTree.Repack.Stock

namespace ViveProofs.Libraries.BTree.Retain.Finish

open Vive.Core Reference Pages
variable {v u : Arena}

private theorem slots (ready : Insert.SlotsReady v old) (holes : Holes v t xs)
    (data : u.toStore=survivors v f) (cells : u.cells=t.cells) (count : u.n=t.n)
    (links : u.links=t.links) (same : v.links.Same t.links) (top : u.top=v.top) (free : u.free=t.free) :
    Insert.SlotsReady u xs := by
  have size : u.cells.size=v.cells.size := by rw [data];exact (Prefix.scanned v f (Nat.le_refl _)).width
  refine ⟨by rw [size,links,same.size];exact ready.links,by rw [top,size];exact ready.capacity,
    by rw [top,count];exact holes.count,?_,holes.unique,by rw [top,cells];exact holes.empty,
    by rw [free];exact holes.free,by rw [links];exact holes.chain⟩
  intro i low
  rw [data] at low
  rw [data,top]
  exact ready.used _ ((Selection.exact_ f v.n).live i low).1

private theorem indexed_ (orig : Insert.Available v) (no : (scan v f k).removed=0) (low : k≤v.n) :
    let u := unchanged v f k
    Insert.Blank u ∨ ∃ t h s, Insert.Stock u t h s := by
  let u := unchanged v f k
  have cap : u.cells.size=v.cells.size := (Prefix.scanned v (complete v f k) (Nat.le_refl _)).width
  rcases orig.index with blank|⟨t,h,s,p⟩
  · exact .inl ⟨blank.root,cap.trans blank.capacity,blank.top,blank.free,blank.count,blank.marker⟩
  have empty_ := (complete_same v f low (Nat.le_refl _)).2.2.2.trans no
  obtain ⟨len,ranks⟩ := preserved v (complete v f k) v.n empty_
  have count : u.n=v.n := len
  have key : Binds u.toStore 0 t.slots := by
    refine ⟨by rw [count];exact p.keys.bound,fun i lo => ?_⟩
    have here : u.slot (0+i)=v.slot (0+i) := congrArg v.slot (ranks _ (by have := p.length;omega))
    rw [here]
    exact p.keys.at_ i lo
  have reserve : 20*(u.cells.size/4+3)≤u.nodes.size := by rw [cap];exact p.reserved
  exact .inr ⟨t,h,s,⟨p.root,p.addr,p.length.trans count.symm,key⟩,p.pool,reserve,p.top,p.free⟩

theorem Outcome.available (result : Outcome v f k u) (orig : Insert.Available v) (low : k≤v.n) :
    Insert.Available u := by
  obtain ⟨_,ready⟩ := orig.slots
  let all_ := complete v f k
  have count := survivors_count v all_
  cases result with
  | kept no =>
    obtain ⟨_,holes⟩ := Holes.scanned ready f low
    have done := complete_same v f low (Nat.le_refl _)
    have ok := slots (u:=unchanged v f k) ready holes (f:=all_) rfl done.2.1 (count.trans done.1)
      rfl (Prefix.scanned v f low).links rfl rfl
    exact ⟨⟨_,ok⟩,indexed_ orig no low⟩
  | @built h w top removed built =>
    let u := rebuilt v all_ w top built.size
    rcases orig.index with blank|⟨_,_,_,old⟩
    · have zero : k=0 := by have := blank.length;omega
      subst k;exact (removed rfl).elim
    have scan_ := Prefix.scanned v all_ (Nat.le_refl _)
    obtain ⟨_,holes⟩ := Holes.scanned ready all_ (Nat.le_refl _)
    have ok := slots (u:=u) ready holes (f:=all_) rfl rfl count rfl scan_.links rfl rfl
    have reserve : 20*(u.cells.size/4+3)≤u.nodes.size := by
      change 20*((scan v all_ v.n).cells.size/4+3)≤w.size
      rw [scan_.width,built.size];exact old.reserved
    obtain ⟨t,p⟩ := built.stock (v:=u) rfl rfl rfl reserve
    exact ⟨⟨_,ok⟩,.inr ⟨t,_,_,p⟩⟩

end ViveProofs.Libraries.BTree.Retain.Finish
