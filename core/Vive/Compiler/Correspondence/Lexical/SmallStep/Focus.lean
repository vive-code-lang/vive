-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Observe

/-! Match a pending source request with an observable physical state.
    The suffix can belong to the next lexical statement. In that
    case the proof identifies the completed phase and its residual
    path, charging the phase's minimum number of instructions. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
abbrev Interest (ω : Type) := Request → Packet → ω → Prop

structure Focus (ω σ : Type) where
  request : Interest ω
  location : σ → Prop

structure Listener (ι : Type) (focus : Focus ω σ) (reply : Region.Meaning Event ω) where
  site : ι
  marks : Watch ι ω
  supply : Responses ι ω
  watches : marks site = focus.request
  responds : supply site = reply

abbrev Route (m : Region.Machine Empty σ) (n : Nat) (x y : σ) := Region.Walk m.step n x [] y

def Detects (m : Region.Machine Empty σ) (goal : σ → Prop) (n : Nat) (x : σ) :=
  ∃ i y, Route m i x y ∧ goal y ∧ n = i+1

namespace Detects

theorem here (seen : goal x) : Detects m goal 1 x := ⟨0,x,.nil,seen,rfl⟩

theorem positive (h : Detects m goal n x) : 0 < n := by obtain ⟨_,_,_,_,rfl⟩ := h; omega

theorem after (path : Route m n x y) (rest : Detects m goal k y) : Detects m goal (n+k) x := by
  obtain ⟨i,z,route,hit,rfl⟩ := rest
  exact ⟨n+i,z,path.append route,hit,rfl⟩

theorem first (h : Detects m goal n x) : goal x ∨ ∃ y j, m.step x [] y ∧ Detects m goal j y ∧ n = j+1 := by
  obtain ⟨_,y,ran,v,rfl⟩ := h
  have empty (l : List Empty) : l = [] := by cases l with | nil => rfl | cons a _ => cases a
  unfold Route at ran
  generalize trace : ([] : List Empty) = tr at ran
  cases ran with
  | nil => exact .inl v
  | cons step rest =>
    simp only [empty] at step rest ⊢
    exact .inr ⟨_,_,step,⟨_,_,rest,v,rfl⟩,rfl⟩

end Detects

/-- A phase may cross a saved adapter frame before it reaches
    the containing worker. Its residual path starts in that worker. -/
structure Horizon (σ : Type) where
  before : Nat → σ → Prop
  path : Nat → σ → σ → Prop
  after : Nat → σ → Prop

def localPath (m : Region.Machine Empty σ) (goal : σ → Prop) : Horizon σ :=
  ⟨Detects m goal,Route m,Detects m goal⟩

abbrev Rel (α ω σ : Type) := α → ω → σ → Prop

def Passed (r : Horizon σ) (supply : Responses ι ω) (c : Code ι α) (s : ω) (x : σ) (post : Rel α ω σ) (k n : Nat) :=
  ∃ a w y i j, Run supply c s a w ∧ post a w y ∧ r.path i x y ∧ r.after j y ∧ n = i+j ∧ k ≤ i

structure Captures {focus : Focus ω σ} (r : Horizon σ) (e : Listener ι focus supply) (c : Code ι α)
    (s : ω) (x : σ) (post : Rel α ω σ) (k : Nat) : Prop where
  forward : Notices e.supply e.marks c s → ∃ n, r.before n x
  backward : ∀ {n}, r.before n x → Notices e.supply e.marks c s ∨ Passed r e.supply c s x post k n

abbrev Sees {focus : Focus ω σ} (m : Region.Machine Empty σ) (e : Listener ι focus supply) (c : Code ι α) :=
  Captures (localPath m focus.location) e c

namespace Captures
variable {r : Horizon σ} {focus : Focus ω σ} {e : Listener ι focus reply} {post : Rel α ω σ}

theorem weaken {other : Rel α ω σ} (h : Captures r e c s x post k) (p : ∀ {i y v w}, r.path i x y → post v w y → other v w y)
    (le : j ≤ k) : Captures r e c s x other j where
  forward := h.forward
  backward := by
    intro _ v
    rcases h.backward v with found|⟨a,u,y,i,l,run,at_,path,rest,n,min⟩
    · exact .inl found
    · exact .inr ⟨a,u,y,i,l,run,p path at_,path,rest,n,Nat.le_trans le min⟩

end Captures

namespace Sees
variable {m : Region.Machine Empty σ} {focus : Focus ω σ} {e : Listener ι focus reply} {post : Rel α ω σ}

theorem done (ok : post a w x) : Sees m e (.done a) w x post 0 where
  forward := by intro h; cases h
  backward := fun h => .inr ⟨a,w,x,0,_,.done,ok,.nil,h,by simp,Nat.le_refl _⟩

theorem advance (none_ : ¬focus.location x) (first : m.step x [] y) (unique : ∀ z, m.step x [] z → z = y)
    (next : Sees m e c s y post (k-1)) : Sees m e c s x post k where
  forward := fun h => by
    obtain ⟨n,v⟩ := next.forward h
    exact ⟨1+n,Detects.after (.cons first .nil) v⟩
  backward := by
    intro n h
    rcases Detects.first h with at_|⟨_,_,go,rest,len⟩
    · exact (none_ at_).elim
    rw [unique _ go] at rest
    rcases next.backward rest with seen|⟨a,u,t,i,j,run,exit_,path,hit,b,low⟩
    · exact .inl seen
    · exact .inr ⟨a,u,t,i+1,j,run,exit_,.cons first path,hit,by omega,by omega⟩

theorem ask {P : Option Packet → ω → σ → Prop}
    (signal : focus.request name args w ↔ focus.location x)
    (invoke : ∀ {v s}, reply ⟨name,args,v⟩ w s → ∃ y, m.step x [] y ∧ P v s y)
    (observe : ∀ {y}, m.step x [] y → ∃ v s, reply ⟨name,args,v⟩ w s ∧ P v s y)
    (rest : ∀ {v s y}, P v s y → Sees m e (next v) s y post (k-1)) :
    Sees m e (.request e.site name args next) w x post k where
  forward := by
    intro h
    cases h with
    | here here => exact ⟨1,Detects.here (signal.mp (e.watches ▸ here))⟩
    | reply r seen =>
      obtain ⟨_,go,rec⟩ := invoke (e.responds ▸ r)
      obtain ⟨n,found⟩ := (rest rec).forward seen
      exact ⟨1+n,Detects.after (.cons go .nil) found⟩
  backward := by
    intro n h
    rcases Detects.first h with at_|⟨_,_,go,h,len⟩
    · exact .inl (.here (e.watches.symm ▸ signal.mpr at_))
    obtain ⟨_,_,resp,ok⟩ := observe go
    have r := e.responds.symm ▸ resp
    rcases (rest ok).backward h with seen|⟨a,u,t,i,j,run,exit_,path,hit,b,low⟩
    · exact .inl (.reply r seen)
    · exact .inr ⟨a,u,t,i+1,j,.send r run,exit_,.cons go path,hit,by omega,by omega⟩

end Sees

end SmallStep

end Vive.Compiler.Correspondence.Lexical
