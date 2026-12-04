-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Relation
import Vive.Compiler.Correspondence.Regions.Interpretation

/-! A symbolic path can proceed silently, ask for a response or reach
    the next statement. These rules relate its remaining computation
    to a span of execution, with the observed replies in order. -/
namespace Vive.Compiler.Correspondence.Lexical
open Region

structure Follows (m : Machine Empty σ) (meaning : Meaning Event δ) (permit : SmallStep.Permission) (focus : SmallStep.Focus δ σ)
    (c : Computation α) (state : δ) (x : σ) (post : α → δ → σ → Prop) (min : Nat) : Prop where
  visible : ∀ (ι : Type) (e : SmallStep.Listener ι focus meaning),
    SmallStep.Sees m e (.compute e.site c) state x post min
  pending : SmallStep.Pending permit meaning c state
  forward : ∀ {log a w}, c.Run log a → Trace meaning state log w →
    ∃ n y, Walk m.step n x [] y ∧ post a w y ∧ min ≤ n
  backward : ∀ {n trace z}, Walk m.step n x trace z → m.ended z →
    ∃ a log w i y j, c.Run log a ∧ Trace meaning state log w ∧ post a w y ∧
      Walk m.step i x [] y ∧ Walk m.step j y trace z ∧ n = i+j ∧ min ≤ i

namespace Follows

variable {m : Machine Empty σ} {meaning : Meaning Event δ} {permit : SmallStep.Permission} {focus : SmallStep.Focus δ σ} {post : α → δ → σ → Prop}

theorem done (h : post a state x) : Follows m meaning permit focus (.done a) state x post 0 where
  visible := fun _ _ => SmallStep.Sees.done h
  pending := .done
  forward := by
    intro log b w r t
    cases r; cases t
    exact ⟨0,_,.nil,h,Nat.le_refl _⟩
  backward := by
    intro n trace z path _
    exact ⟨a,[],state,0,x,n,.done,.nil,h,.nil,path,by simp,Nat.le_refl _⟩

theorem advance (quiet : ¬focus.location x) (active : ¬m.ended x) (first : m.step x [] y)
    (unique : ∀ {tr z}, m.step x tr z → tr = [] ∧ z = y)
    (rest : Follows m meaning permit focus c w y post (cost-1)) :
    Follows m meaning permit focus c w x post cost where
  visible := fun i e => SmallStep.Sees.advance quiet first (fun _ t => (unique t).2) (rest.visible i e)
  pending := rest.pending
  forward := by
    intro log a state r t
    obtain ⟨n,y,u,h,k⟩ := rest.forward r t
    exact ⟨n+1,y,.cons first u,h,by omega⟩
  backward := by
    intro n trace z path stop
    cases path with
    | nil => exact (active stop).elim
    | cons s tail =>
      obtain ⟨rfl,rfl⟩ := unique s
      obtain ⟨a,log,w,i,v,j,r,t,h,u,b,count,k⟩ := rest.backward tail stop
      exact ⟨a,log,w,i+1,v,j,r,t,h,.cons first u,b,by omega,by omega⟩

theorem ask (signal : focus.request name args w ↔ focus.location x) (can : permit name args) (active : ¬m.ended x) {P : Option Packet → δ → σ → Prop}
    (invoke : ∀ {out s}, meaning ⟨name,args,out⟩ w s → ∃ y, m.step x [] y ∧ P out s y)
    (observe : ∀ {tr y}, m.step x tr y → tr = [] ∧ ∃ out s, meaning ⟨name,args,out⟩ w s ∧ P out s y)
    (rest : ∀ {out s y}, P out s y → Follows m meaning permit focus (k out) s y post (cost-1)) :
    Follows m meaning permit focus (.ask name args k) w x post cost where
  visible := fun i e => SmallStep.Sees.ask signal invoke (fun t => (observe t).2) (fun ok => (rest ok).visible i e)
  pending := .ask can (fun h => by
    obtain ⟨_,_,ok⟩ := invoke h
    exact (rest ok).pending)
  forward := by
    intro log a state r t
    cases r with
    | ask r =>
      cases t with
      | cons s t =>
        obtain ⟨y,step,h⟩ := invoke s
        obtain ⟨n,z,path,out,bound⟩ := (rest h).forward r t
        exact ⟨n+1,z,.cons step path,out,by omega⟩
  backward := by
    intro n trace z path stop
    cases path with
    | nil => exact (active stop).elim
    | cons s tail =>
      obtain ⟨rfl,answer,world,seen,h⟩ := observe s
      obtain ⟨a,log,w,i,v,j,r,t,done,u,b,count,bound⟩ := (rest h).backward tail stop
      exact ⟨a,_,w,i+1,v,j,.ask r,.cons seen t,done,.cons s u,b,by omega,by omega⟩

theorem strengthen {q : α → δ → σ → Prop} (r : Follows m meaning permit focus c w x post cost)
    (imp : ∀ {n y b a}, Walk m.step n x [] y → post b a y → q b a y) :
    Follows m meaning permit focus c w x q cost where
  visible := fun i e => ((r.visible i e).weaken imp (Nat.le_refl _))
  pending := r.pending
  forward := by
    intro l a w h t
    obtain ⟨n,y,path,out,k⟩ := r.forward h t
    exact ⟨n,y,path,imp path out,k⟩
  backward := by
    intro n trace z h t
    obtain ⟨a,log,w,i,y,j,src,used,out,p,s,count,k⟩ := r.backward h t
    exact ⟨a,log,w,i,y,j,src,used,imp p out,p,s,count,k⟩

theorem tracks (h : ∀ {a w x}, pre a w x → Follows m meaning permit focus (c a) w x post cost) :
    Tracks m meaning pre (Computation.action c) post cost where
  forward := by
    rintro ⟨a,w⟩ x _ ⟨b,t⟩ ready ⟨rfl,_,s,supplied⟩
    exact (h ready).forward s supplied
  backward := by
    rintro ⟨a,w⟩ x n trace z ready run stop
    obtain ⟨b,log,t,i,y,j,s,supplied,out,p,q,count,k⟩ := (h ready).backward run stop
    exact ⟨(b,t),i,y,[],j,trace,⟨rfl,log,s,supplied⟩,out,p,q,count,rfl,k⟩

theorem relates (h : ∀ {a w x}, pre a w x → Follows m meaning permit focus (c a) w x post cost) :
    SmallStep.Relates m permit focus meaning pre (.compute (ι := ι) c) post cost :=
  ⟨tracks h,fun env {_ _ _} init => (h init).pending.safe env,fun e {_ _ _} init => (h init).visible _ e⟩

end Follows

end Vive.Compiler.Correspondence.Lexical
