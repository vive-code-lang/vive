-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! A source region relates its input, observed events and output. Its
    implementation occupies a span of machine execution, which can vary
    with the input. Composing regions preserves the event sequence.
    Repetition needs a step on a backedge to recover a source execution
    from a finite machine execution. -/
namespace Vive.Compiler.Correspondence

abbrev Region (E α β : Type) := α → List E → β → Prop

namespace Region

def pure (f : α → β) : Region E α β := fun a events b => events = [] ∧ b = f a

def seq (r : Region E α β) (s : Region E β γ) : Region E α γ := fun a events c =>
  ∃ b left right, r a left b ∧ s b right c ∧ events = left ++ right

def cases (r : Region E α γ) (s : Region E β γ) : Region E (α ⊕ β) γ := Sum.elim r s

/-- Each recurrence continues with its new state on the left or exits
    with a result on the right. Bounds on iteration are unnecessary. -/
inductive Repeat (body : Region E α (α ⊕ β)) : Region E α β where
  | stop (last : body x trace (.inr out)) : Repeat body x trace out
  | more (first : body x left (.inl y)) (rest : Repeat body y right out) :
      Repeat body x (left ++ right) out

/-- A finite number of machine transitions. Silent steps cost one too. -/
inductive Walk (step : Region E σ σ) : Nat → Region E σ σ where
  | nil : Walk step 0 x [] x
  | cons (first : step x left y) (rest : Walk step n y right z) :
      Walk step (n+1) x (left ++ right) z

theorem Walk.append (a : Walk step n x left y) (b : Walk step k y right z) :
    Walk step (n+k) x (left ++ right) z := by
  induction a with
  | nil => simpa using b
  | cons h _ ih => simpa only [Nat.succ_add,List.append_assoc] using Walk.cons h (ih b)

structure Machine (E σ : Type) where
  step : Region E σ σ
  ended : σ → Prop

/-- Forward simulation constructs a machine path for every source
    execution. Backward simulation cuts any path to a terminal state
    at the end of this region, recovering the same source events. -/
structure Matches (m : Machine E σ) (enter : α → σ → Prop) (source : Region E α β)
    (leave : β → σ → Prop) (minimum := 0) : Prop where
  forward : ∀ {a x trace b}, enter a x → source a trace b →
    ∃ n y, Walk m.step n x trace y ∧ leave b y ∧ minimum ≤ n
  backward : ∀ {a x n trace z}, enter a x → Walk m.step n x trace z → m.ended z →
    ∃ b k y left j right, source a left b ∧ leave b y ∧ Walk m.step k x left y ∧
      Walk m.step j y right z ∧ n = k+j ∧ trace = left ++ right ∧ minimum ≤ k

namespace Matches

variable {m : Machine E σ} {enter : α → σ → Prop} {mid : β → σ → Prop} {leave : γ → σ → Prop}

theorem pure (h : ∀ {a x}, enter a x → mid (f a) x) : Matches m enter (.pure f) mid where
  forward := by
    rintro a x _ _ ready ⟨rfl,rfl⟩
    exact ⟨0,x,.nil,h ready,Nat.zero_le _⟩
  backward := by
    intro a x n trace z ready run _
    exact ⟨f a,0,x,[],n,trace,⟨rfl,rfl⟩,h ready,.nil,run,by simp⟩

/-- One source operation and one machine step with the same events. -/
theorem step (active : ∀ {a x}, enter a x → ¬m.ended x)
    (next : ∀ {a x trace b}, enter a x → r a trace b → ∃ y, m.step x trace y ∧ mid b y)
    (prev : ∀ {a x trace y}, enter a x → m.step x trace y → ∃ b, r a trace b ∧ mid b y) :
    Matches m enter r mid 1 where
  forward := by
    intro a x trace b ready run
    obtain ⟨y,h,done⟩ := next ready run
    exact ⟨1,y,by simpa using Walk.cons h .nil,done,Nat.le_refl _⟩
  backward := by
    intro a x n trace z ready path terminal
    cases path with
    | nil => exact (active ready terminal).elim
    | cons first rest =>
      obtain ⟨b,h,done⟩ := prev ready first
      exact ⟨b,1,_,_,_,_,h,done,by simpa using Walk.cons first .nil,rest,by omega,rfl,Nat.le_refl _⟩

theorem consequence (h : Matches m enter r mid k)
    (pre : ∀ {a x}, enter' a x → enter a x) (post : ∀ {b y}, mid b y → mid' b y)
    (cost : j ≤ k) : Matches m enter' r mid' j where
  forward := by
    intro a x trace b ready run
    obtain ⟨n,y,path,out,bound⟩ := h.forward (pre ready) run
    exact ⟨n,y,path,post out,Nat.le_trans cost bound⟩
  backward := by
    intro a x n trace z ready path terminal
    obtain ⟨b,l,y,left,r,right,run,out,first,rest,count,eq,bound⟩ := h.backward (pre ready) path terminal
    exact ⟨b,l,y,left,r,right,run,post out,first,rest,count,eq,Nat.le_trans cost bound⟩

theorem seq (first : Matches m enter r mid k) (second : Matches m mid s leave j) :
    Matches m enter (.seq r s) leave (k+j) where
  forward := by
    rintro a x trace c ready ⟨b,left,right,l,r,rfl⟩
    obtain ⟨n,y,u,seen,b₁⟩ := first.forward ready l
    obtain ⟨p,z,v,done,b₂⟩ := second.forward seen r
    exact ⟨n+p,z,u.append v,done,Nat.add_le_add b₁ b₂⟩
  backward := by
    intro a x n trace z ready path terminal
    obtain ⟨b,l,y,left,_,_,src₁,seen,u,p,e₁,rfl,b₁⟩ := first.backward ready path terminal
    obtain ⟨c,r,w,right,t,suffix,src₂,done,v,q,e₂,rfl,b₂⟩ := second.backward seen p terminal
    exact ⟨c,l+r,w,left++right,t,suffix,⟨b,left,right,src₁,src₂,rfl⟩,done,u.append v,q,
      by omega,(List.append_assoc ..).symm,Nat.add_le_add b₁ b₂⟩

theorem cases (first : Matches m enter r leave k) (second : Matches m mid s leave k) :
    Matches m (Sum.elim enter mid) (.cases r s) leave k where
  forward := by
    rintro (a|b) x trace c ready run
    · exact first.forward ready run
    · exact second.forward ready run
  backward := by
    rintro (a|b) x n trace z ready path terminal
    · exact first.backward ready path terminal
    · exact second.backward ready path terminal

theorem loop (iteration : Matches m enter body (Sum.elim enter mid) 1) :
    Matches m enter (.Repeat body) mid 1 where
  forward := by
    intro a x trace b ready run
    induction run generalizing x with
    | stop last => exact iteration.forward ready last
    | more first rest ih =>
      obtain ⟨k,y,p,next,bound⟩ := iteration.forward ready first
      obtain ⟨j,z,q,seen,_⟩ := ih next
      exact ⟨k+j,z,p.append q,seen,by omega⟩
  backward := by
    intro a x n
    induction n using Nat.strongRecOn generalizing a x with
    | ind n ih =>
      intro trace z ready path terminal
      obtain ⟨next,k,y,left,j,right,src,seen,p,q,count,rfl,bound⟩ := iteration.backward ready path terminal
      cases next with
      | inr b => exact ⟨b,k,y,left,j,right,.stop src,seen,p,q,count,rfl,bound⟩
      | inl a =>
        obtain ⟨b,l,w,more,t,suffix,src',done,u,v,c,rfl,_⟩ := ih j (by omega) seen q terminal
        exact ⟨b,k+l,w,left++more,t,suffix,.more src src',done,p.append u,v,by omega,
          (List.append_assoc ..).symm,by omega⟩


/-- At a complete entry the last region exit is terminal. Consequently
    the target cannot take extra steps after that exit. -/
theorem finished {P : β → Prop} {Q : σ → Prop} (h : Matches m enter r mid k) (initial : enter a x)
    (terminal : ∀ {b y}, mid b y → m.ended y)
    (stopped : ∀ {y l z}, m.ended y → ¬m.step y l z)
    (same : ∀ {b y}, mid b y → (P b ↔ Q y)) :
    (∃ b, r a events b ∧ P b) ↔ (∃ n z, Walk m.step n x events z ∧ m.ended z ∧ Q z) := by
  constructor
  · rintro ⟨b,src,ans⟩
    obtain ⟨n,z,path,out,_⟩ := h.forward initial src
    exact ⟨n,z,path,terminal out,(same out).mp ans⟩
  · rintro ⟨n,z,path,done,ans⟩
    obtain ⟨b,_,y,_,_,_,src,out,_,suffix,_,rfl,_⟩ := h.backward initial path done
    cases suffix with
    | nil => exact ⟨b,by simpa using src,(same out).mpr ans⟩
    | cons first _ => exact (stopped (terminal out) first).elim

end Matches
end Region
end Vive.Compiler.Correspondence
