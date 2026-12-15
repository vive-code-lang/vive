-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Chain

namespace ViveProofs.Libraries.BTree.Pages

open Resident.Stable (Indices)

/-- Allocated pages below the high water mark are partitioned
    between the tree and the stack of recycled addresses. -/
structure Supply where
  top : Nat
  head : Nat
  spare : List Nat

def Supply.pick (s : Supply) := if s.head=0 then s.top else s.head
def Supply.next (s : Supply) (w : Indices) : Supply :=
  if s.head=0 then ⟨s.top+20,0,[]⟩ else ⟨s.top,w.map s.head,s.spare.tail⟩

structure Pool (w : Indices) (pages : List Nat) (s : Supply) : Prop where
  width : w.size < UInt64.size
  capacity : s.top ≤ w.size
  count : s.top=20*(pages.length+s.spare.length+1)
  area : ∀ a, a ∈ pages++s.spare → Extent w a ∧ a<s.top
  unique : (pages++s.spare).Nodup
  chain : Chain w 0 s.spare s.head

namespace Pool

variable {w u : Indices} {s : Supply} {xs ys : List Nat}

theorem distinct (p : Pool w xs s) : xs.Nodup := (List.pairwise_append.mp p.unique).1

theorem top (p : Pool w xs s) : s.top < UInt64.size := Nat.lt_of_le_of_lt p.capacity p.width
theorem head (p : Pool w xs s) : s.head < UInt64.size := p.chain.fit (by decide) p.width

theorem reorder (p : Pool w xs s) (perm : xs.Perm ys) : Pool w ys s := by
  have all_ := List.Perm.append_right s.spare perm
  exact ⟨p.width,p.capacity,by rw [←perm.length_eq];exact p.count,
    fun a hit => p.area a (all_.mem_iff.mpr hit),all_.nodup_iff.mp p.unique,p.chain⟩

theorem moved (p : Pool w xs s) (e : Changed w u xs) : Pool u xs s := by
  have pair := (List.pairwise_append.mp p.unique).2.2
  have keep : Clear s.spare xs := fun i a b => pair i b i a rfl
  exact ⟨e.size ▸ p.width,e.size ▸ p.capacity,p.count,
    fun a hit => ⟨(p.area a hit).1.moved e.toSame,(p.area a hit).2⟩,p.unique,p.chain.moved e keep⟩

theorem allocate (p : Pool w xs s) (room : 20*(xs.length+2) ≤ w.size) :
    Pool w (s.pick::xs) (s.next w) := by
  obtain ⟨end_,a,spare⟩ := s
  obtain ⟨width,capacity,count,area,nd,chain⟩ := p
  change Chain w 0 spare a at chain
  cases chain with
  | nil =>
    simp only [Supply.pick,Supply.next,↓reduceIte]
    change end_=20*(xs.length+0+1) at count
    simp only [List.append_nil] at area nd
    have fresh : end_ ∉ xs := fun hit => by have := (area _ hit).2;omega
    have addr : Extent w end_ := ⟨by omega,by omega,by omega⟩
    refine ⟨width,by change end_+20 ≤ w.size;omega,by simp;omega,?_,by simp [fresh,nd],.nil⟩
    intro i mem
    simp only [List.append_nil,List.mem_cons] at mem
    rcases mem with eq | old
    · subst i
      exact ⟨addr,by change end_ < end_+20;omega⟩
    have low : i < end_ := (area i old).2
    exact ⟨(area i old).1,show i < end_+20 by omega⟩
  | @cons a b rest addr link chain =>
    have nonzero : a ≠ 0 := Nat.ne_of_gt addr.positive
    simp only [Supply.pick,Supply.next,if_neg nonzero,List.tail_cons]
    have perm : (xs++a::rest).Perm ((a::xs)++rest) := List.perm_middle
    refine ⟨width,capacity,?_,fun i hit => area i (perm.mem_iff.mpr hit),perm.nodup_iff.mp nd,?_⟩
    · simp only [List.length_cons] at count ⊢;omega
    rw [link];exact chain

theorem address (p : Pool w (a::xs) s) : Extent w a := (p.area a (by simp)).1
theorem fresh (p : Pool w (a::xs) s) : a ∉ xs := (List.nodup_cons.mp p.distinct).1

end Pool

end ViveProofs.Libraries.BTree.Pages
