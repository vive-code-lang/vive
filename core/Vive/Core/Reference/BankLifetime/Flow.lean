-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Table

namespace Vive.Core.Reference.BankLifetime
namespace Table

variable {s t u a b c d : Table} {m n k : Nat} {x y : Resident}

def Source (s : Table) (y : Resident) := ∃ x, s.Occurs x ∧ x.since y

structure Fresh (lo hi : Nat) (x : Resident) : Prop where
  lower : lo ≤ x.name
  upper : x.name < hi
  minted : x.minted

/-- The second case accounts for private banks introduced on calls and
    worker starts. Interleavings use consecutive private-name intervals. -/
structure Flow (s : Table) (m : Nat) (t : Table) (n : Nat) : Prop where
  more : m ≤ n
  names : s.NamedBelow m → t.Unique
  follows : ∀ y, t.Occurs y → s.Source y ∨ Fresh m n y

theorem Flow.named (h : Flow s m t n) (prior : s.NamedBelow m) : t.NamedBelow n := by
  refine ⟨h.names prior,?_⟩
  intro y got
  rcases h.follows _ got with ⟨x,at_,rel⟩|fresh
  · have name_ : x.name = y.name := rel.name
    exact name_ ▸ Nat.lt_of_lt_of_le (prior.bound x at_) h.more
  · exact fresh.upper

theorem Flow.valid (h : Flow s m t n) (prior : s.Valid m) : t.Valid n := by
  refine ⟨h.named prior.toNamedBelow,?_⟩
  intro y got
  rcases h.follows _ got with ⟨x,at_,rel⟩|fresh
  · exact rel.minted (prior.issued _ at_)
  · exact fresh.minted

theorem Flow.same (s : Table) (m : Nat) : Flow s m s m :=
  ⟨Nat.le_refl _,NamedBelow.unique,fun _ got => .inl ⟨_,got,.same _ _⟩⟩

theorem Flow.vacate (s : Table) (m : Nat) : Flow s m empty m :=
  ⟨Nat.le_refl _,by rintro _ _ _ _ _ h; contradiction,by rintro _ ⟨_,h⟩; contradiction⟩

theorem Flow.trans (h : Flow s m t n) (v : Flow t n u k) : Flow s m u k := by
  refine ⟨Nat.le_trans h.more v.more,fun prior => v.names (h.named prior),?_⟩
  intro y at_
  rcases v.follows _ at_ with ⟨mid,held,tail⟩|fresh
  · rcases h.follows _ held with ⟨x,old,head⟩|new
    · exact .inl ⟨x,old,head.trans tail⟩
    · have eq : mid.name = y.name := tail.name
      exact .inr ⟨eq ▸ new.lower,eq ▸ Nat.lt_of_lt_of_le new.upper v.more,tail.minted new.minted⟩
  · exact .inr ⟨Nat.le_trans h.more fresh.lower,fresh.upper,fresh.minted⟩

private theorem Flow.apart (l : Flow a m b n) (r : Flow c n d k) (start : (pair a c).NamedBelow m) :
    b.Apart d := by
  intro x y left right eq
  rcases r.follows _ right with ⟨v,held,rv⟩|new
  · have ry : v.name = y.name := rv.name
    rcases l.follows _ left with ⟨u,old,lu⟩|fresh
    · exact (pair_unique.mp start.unique).2.2 u v old held (lu.name.trans (eq.trans ry.symm))
    · have small := start.right.bound v held
      have large := fresh.lower
      omega
  · have small := (l.named start.left).bound x left
    have large := new.lower
    omega

theorem Flow.join (l : Flow a m b n) (r : Flow c n d k) : Flow (pair a c) m (pair b d) k := by
  refine ⟨Nat.le_trans l.more r.more,?_,?_⟩
  · intro names
    exact pair_unique.mpr ⟨l.names names.left,r.names (names.right.more l.more),l.apart r names⟩
  · intro x got
    rcases pair_occurs.mp got with at_ | at_
    · rcases l.follows _ at_ with ⟨v,old,rel⟩|new
      · exact .inl ⟨_,pair_occurs.mpr (.inl old),rel⟩
      · exact .inr ⟨new.lower,Nat.lt_of_lt_of_le new.upper r.more,new.minted⟩
    · rcases r.follows _ at_ with ⟨v,old,rel⟩|new
      · exact .inl ⟨_,pair_occurs.mpr (.inr old),rel⟩
      · exact .inr ⟨Nat.le_trans l.more new.lower,new.upper,new.minted⟩

/-- Splitting or restoring a set of slots transfers each existing bank
    to at most one destination. Additional destinations must be fresh. -/
theorem Flow.reindex (edge : s.Index → t.Index → Prop)
    (linear : ∀ i j h, edge i j → edge i h → j = h)
    (source : ∀ j y, t.get j = some y → ∃ i x, s.get i = some x ∧ edge i j ∧ x.since y) :
    Flow s n t n := by
  refine ⟨Nat.le_refl _,?_,?_⟩
  · intro named j h x y left right eq
    obtain ⟨i,u,at_,p,prior⟩ := source j x left
    obtain ⟨k,v,at',q,later⟩ := source h y right
    cases named.unique i k _ _ at_ at' (prior.name.trans (eq.trans later.name.symm))
    exact linear i j h p q
  · rintro y ⟨j,at_⟩
    obtain ⟨i,x,held,_,rel⟩ := source j y at_
    exact .inl ⟨x,⟨i,held⟩,rel⟩

theorem Flow.frame (h : Evolution ss rs us ts) : Flow (Table.frame ss rs) n (Table.frame us ts) n := by
  refine ⟨Nat.le_refl _,fun prior => frame_unique.mpr (h.names (frame_unique.mp prior.unique)),?_⟩
  rintro ⟨row,v⟩ ⟨i,found⟩
  obtain ⟨_,held,rfl⟩ := frame_get.mp found
  obtain ⟨j,r,at_,rel⟩ := h.follows i row held
  exact .inl ⟨_,frame_occurs at_,rel⟩

theorem Flow.first (h : Flow s m t n) (names : s.NamedBelow m)
    (old : s.Occurs x) (now : t.Occurs y) (eq : x.name = y.name) : x.since y := by
  rcases h.follows _ now with ⟨v,held,link⟩|new
  · cases names.unique.same old held (eq.trans link.name.symm)
    exact link
  · have lt := names.bound x old
    have le := new.lower
    omega

end Table

end Vive.Core.Reference.BankLifetime
