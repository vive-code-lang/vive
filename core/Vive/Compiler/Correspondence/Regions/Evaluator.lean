-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Regions

/-! Execute a region using a concrete interpretation of its events.
    Its mathematical runs have no fuel parameter. Each finite run gives
    a sufficient fuel for the evaluator under any interpretation that
    supplies its recorded responses. -/
namespace Vive.Compiler.Correspondence.Region

abbrev Allowed (permits : E → Prop) (events : List E) := ∀ e ∈ events, permits e

theorem Allowed.split {p : E → Prop} (h : Allowed p (left++right)) : Allowed p left ∧ Allowed p right :=
  ⟨fun _ hit => h _ (List.mem_append_left _ hit),fun _ hit => h _ (List.mem_append_right _ hit)⟩

theorem Allowed.append {p : E → Prop} (a : Allowed p left) (b : Allowed p right) : Allowed p (left++right) :=
  fun _ hit => (List.mem_append.mp hit).elim (a _) (b _)

structure Evaluator (permits : Ω → E → Prop) (r : Region E α β) where
  exec : Nat → Ω → α → Option (List E × β)
  sound : ∀ {fuel p a l b}, exec fuel p a = some (l,b) → r a l b ∧ Allowed (permits p) l
  enough : ∀ {a l b}, r a l b → ∃ n, ∀ {fuel p}, n ≤ fuel → Allowed (permits p) l → exec fuel p a = some (l,b)

namespace Evaluator
variable {permits : Ω → E → Prop}

def pure (f : α → β) : Evaluator permits (.pure f) where
  exec := fun _ _ a => some ([],f a)
  sound := by rintro _ _ _ _ _ h; cases h; exact ⟨⟨rfl,rfl⟩,by simp [Allowed]⟩
  enough := by rintro _ _ _ ⟨rfl,rfl⟩; exact ⟨0,fun _ _ => rfl⟩

def cases (a : Evaluator permits r) (b : Evaluator permits s) : Evaluator permits (.cases r s) where
  exec := fun n p => Sum.elim (a.exec n p) (b.exec n p)
  sound := by
    rintro n p (x|y) l z h
    · exact a.sound h
    · exact b.sound h
  enough := by
    rintro (x|y) l z h
    · exact a.enough h
    · exact b.enough h

private def chain (first : Option (List E × α)) (k : α → Option (List E × β)) : Option (List E × β) := do
  let (left,a) ← first
  let (right,b) ← k a
  return (left++right,b)

private theorem chain_iff : chain first k = some (trace,z) ↔
    ∃ a left right, first = some (left,a) ∧ k a = some (right,z) ∧ trace = left++right := by
  constructor
  · intro r
    cases first with
    | none => cases r
    | some pair =>
      rcases pair with ⟨l,x⟩
      cases h : k x with
      | none => simp [chain,h] at r
      | some pair =>
        rcases pair with ⟨t,y⟩
        simp [chain,h] at r
        obtain ⟨rfl,rfl⟩ := r
        exact ⟨x,l,t,rfl,h,rfl⟩
  · rintro ⟨x,l,t,rfl,h,rfl⟩
    simp [chain,h]

def seq (a : Evaluator permits r) (b : Evaluator permits s) : Evaluator permits (.seq r s) where
  exec := fun n p x => chain (a.exec n p x) (b.exec n p)
  sound := by
    intro n p x trace z h
    obtain ⟨y,_,_,l,r,rfl⟩ := chain_iff.mp h
    obtain ⟨u,ok⟩ := a.sound l
    obtain ⟨v,ok'⟩ := b.sound r
    exact ⟨⟨y,_,_,u,v,rfl⟩,ok.append ok'⟩
  enough := by
    rintro x tr z ⟨y,l,r,u,v,rfl⟩
    obtain ⟨i,enough⟩ := a.enough u
    obtain ⟨j,enough'⟩ := b.enough v
    refine ⟨max i j,?_⟩
    intro n p h ok
    obtain ⟨l',r'⟩ := ok.split
    exact chain_iff.mpr ⟨y,l,r,enough (by omega) l',enough' (by omega) r',rfl⟩

variable {body : Region E α (α ⊕ β)}

private def recur (b : Evaluator permits body) : Nat → Ω → α → Option (List E × β)
  | 0,_,_ => none
  | n+1,p,x => chain (b.exec n p x) (Sum.elim (recur b n p) (fun out => some ([],out)))

def loop (b : Evaluator permits body) : Evaluator permits (.Repeat body) where
  exec := recur b
  sound := by
    intro n
    induction n with
    | zero => intros; contradiction
    | succ n ih =>
      intro p x tr z h
      obtain ⟨a,left,right,l,r,rfl⟩ := chain_iff.mp h
      obtain ⟨src,allowed⟩ := b.sound l
      cases a with
      | inr y => cases r; simpa using And.intro (Repeat.stop src) allowed
      | inl y =>
        obtain ⟨r,rest⟩ := ih r
        exact ⟨.more src r,allowed.append rest⟩
  enough := by
    intro x tr z h
    induction h with
    | stop last =>
      obtain ⟨k,enough⟩ := b.enough last
      refine ⟨k+1,?_⟩
      rintro (_|n) p large ok
      · omega
      · exact chain_iff.mpr ⟨.inr _,_,[],enough (by omega) ok,rfl,by simp⟩
    | more l _ ih =>
      obtain ⟨k,enough⟩ := b.enough l
      obtain ⟨j,rest⟩ := ih
      refine ⟨max k j + 1,?_⟩
      rintro (_|n) p large ok
      · omega
      · obtain ⟨u,v⟩ := ok.split
        exact chain_iff.mpr ⟨.inl _,_,_,enough (by omega) u,rest (by omega) v,rfl⟩

end Evaluator
end Vive.Compiler.Correspondence.Region
