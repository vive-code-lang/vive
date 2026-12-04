-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Dynamic.Step

/-! Joining two abstract frames preserves all shared SSA names when the join is idempotent. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
def both (op : α → α → α) (s t : Store α) : Store α := fun i => op (s i) (t i)

def combine (op : α → α → α) (s t : Cache α) (pc : Nat) : Option (Store α) := do
  return both op (← s pc) (← t pc)

private theorem denote_join (idem : ∀ x, op x x = x) (h₁ : denotes v a key = some x) (h₂ : denotes v b key = some y) :
    denotes v (combine op a b) key = some (op x y) := by
  cases key <;> try simp_all [denotes]
  obtain ⟨s,one,rfl⟩ := h₁
  obtain ⟨t,two,rfl⟩ := h₂
  simp [denotes,combine,one,two,both]

theorem Agrees.combine (idem : ∀ x, op x x = x) (a : Agrees r v s) (b : Agrees r v t) :
    Agrees r v (combine op s t) := by
  intro pc frame hit
  unfold Dynamic.combine at hit
  obtain ⟨x,hx,hit⟩ := Option.bind_eq_some.mp hit
  obtain ⟨y,hy,hit⟩ := Option.bind_eq_some.mp hit
  cases Option.some.inj hit
  exact ⟨(a hx).1,fun name => denote_join idem ((a hx).2 name) ((b hy).2 name)⟩

theorem Holds.join (idem : ∀ x, op x x = x) (a : Holds r value pc s) (b : Holds r value pc t) :
    Holds r value pc (both op s t) := by
  obtain ⟨x,l,hx⟩ := a
  obtain ⟨y,u,hy⟩ := b
  exact ⟨_,l.combine idem u,by simp [combine,hx,hy]⟩

end ViveProofs.Optimization.Naming.Dynamic
