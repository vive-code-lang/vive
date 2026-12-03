-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Path

namespace ViveProofs.Effects.Package
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)

def Memo (s : Scope) (st : ExportState) :=
  ∀ m n f, Known s m → st.signatures[key m n]? = some f → Resolves s m n f

def Extends (st out : ExportState) := ∀ (k : String) (f : Member), st.signatures[k]? = some f → out.signatures[k]? = some f

def Idle (st : ExportState) := ∀ k, ¬st.active.contains k

structure Checked (s : Scope) (m : Interface) (n : String) (fn : Member) (st next : ExportState) : Prop where
  resolved : Resolves s m n fn
  memo : Memo s next
  active : ∀ k, next.active.contains k = st.active.contains k
  extends_ : Extends st next
  cached : m.members[n]? = none → next.signatures[key m n]? = some fn

theorem Checked.idle (ok : Checked s m n fn st out) (idle : Idle st) : Idle out := fun k => by
  rw [ok.active]; exact idle k

theorem empty (s : Scope) : Memo s {} ∧ Idle {} := by simp [Memo,Idle]

def enter (st : ExportState) (key : String) := {st with active := st.active.insert key}

def save (st : ExportState) (key : String) (f : Member) :=
  {active := st.active.erase key, signatures := st.signatures.insert key f : ExportState}

theorem existing (hit : m.members[n]? = some f) : forwarded s m n st = .ok (f,st) := by rw [forwarded,hit];rfl

theorem cached (miss : m.members[n]? = none) (hit : st.signatures[key m n]? = some f) :
    forwarded s m n st = .ok (f,st) := by rw [forwarded,miss]; dsimp only; rw [hit]; rfl

theorem descent (absent : m.members[n]? = none) (miss : st.signatures[key m n]? = none) :
    forwarded s m n st = .ok (fn,out) ↔ ∃ d route target next,
      m.forwards[n]? = some d ∧ ¬st.active.contains (key m n) ∧ forwardTarget s m n d = .ok route ∧
      forwarded s route.owner route.callee (enter st (key m n)) = .ok (target,next) ∧
      forwardMember s m d route target = .ok fn ∧ out = save next (key m n) fn := by
  rw [forwarded,absent]
  dsimp only
  rw [miss]
  dsimp only
  split
  · rename_i no
    simp [no]
  · rename_i d decl
    split
    · rename_i busy
      simp [key,busy]
    split
    · rename_i why err
      simp [decl,err]
    · rename_i route path
      rename_i free
      simp only [pure_bind]
      constructor
      · intro run
        obtain ⟨⟨t,next⟩,call,run⟩ := bind_ok run
        obtain ⟨_,adapt,ret⟩ := bind_ok run
        cases ret
        exact ⟨d,route,t,next,decl,free,path,call,adapt,rfl⟩
      · rintro ⟨_,_,_,_,found,_,go,call,adapt,rfl⟩
        cases Option.some.inj (decl.symm.trans found)
        cases Except.ok.inj (path.symm.trans go)
        unfold enter key at call
        rw [call]; simp [adapt,save,bind,Except.bind,pure,Except.pure]


private theorem Memo.save (memo : Memo s st) (known : Known s m) (plan : Resolves s m n f) :
    Memo s (save st (key m n) f) := by
  intro module name out seen hit
  simp only [Package.save,Std.HashMap.getElem?_insert] at hit
  split at hit
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := same known seen (eq_of_beq eq)
    cases Option.some.inj hit
    exact plan
  · exact memo _ _ _ seen hit

private theorem carried (no : st.signatures[root]? = none) (h : Extends (enter st root) next) :
    Extends st (save next root f) := by
  intro k g hit
  have eq : root ≠ k := by rintro rfl; cases no.symm.trans hit
  simpa [save,Std.HashMap.getElem?_insert,eq] using h _ _ hit

/-- Every successful request has a finite derivation. Cache entries stay
    valid, and the active call stack is restored on return. -/
theorem checked (coh : Coherent s) (known : Known s m) (memo : Memo s st)
    (ok : forwarded s m n st = .ok (f,out)) : Checked s m n f st out := by
  induction m,n,st using forwarded.induct s generalizing f out with
  | case1 m n st row member _ =>
    rw [existing member] at ok
    cases ok
    exact ⟨.member member,memo,fun _ => rfl,fun _ _ h => h,fun bad => by cases member.symm.trans bad⟩
  | case2 m n st no ih =>
    have absent : m.members[n]? = none := by
      cases e : m.members[n]? <;> first | rfl | exact (no _ e).elim
    cases hit : st.signatures[key m n]? with
    | some row =>
      rw [cached absent hit] at ok
      cases ok
      exact ⟨memo _ _ _ known hit,memo,fun _ => rfl,fun _ _ h => h,fun _ => hit⟩
    | none =>
      obtain ⟨d,r,t,after,decl,free,path,walk,write,rfl⟩ := (descent absent hit).mp ok
      have to_ := (destination_iff coh).mp path
      have rec_ := ih d decl free r path to_.known memo walk
      have plan := Resolves.alias absent decl to_ rec_.resolved ((projection_iff coh).mp write)
      refine ⟨plan,rec_.memo.save known plan,?_,carried hit rec_.extends_,by simp [save]⟩
      intro k
      simp only [save,Std.HashSet.contains_erase,rec_.active,Std.HashSet.contains_insert]
      by_cases h : key m n = k
      · subst k; simp [free]
      · have ne : (memberName m.package m.name n == k) = false := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp h)
        simp [key,ne]

end ViveProofs.Effects.Package
