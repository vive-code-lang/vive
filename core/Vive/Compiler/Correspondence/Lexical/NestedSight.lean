-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.NestedSteps
import Vive.Compiler.Correspondence.Lexical.SmallStep.Focus
import Vive.Compiler.Correspondence.Lexical.SmallStep.Signals

/-! A pending operation can occur in a transparent frame or after
    that frame returns. Count instructions in the enclosing worker
    through the observed call. An operation within an adapter has
    zero cost in that worker until dispatch from the caller. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference Region.Reference
open SmallStep (Detects Horizon Route)

namespace Nested

def survey (m : Steps σ) (mark : MachineState σ → Prop) : Saved → Nat → MachineState σ → Prop
  | [],n,x => Detects m mark n x
  | k::ks,n,x => (n = 0 ∧ ∃ i, Detects m mark i x) ∨
      ∃ (out : Machine.Stop) (w : World σ) (i : Nat), Route m i x (.stop out w.1,w.2) ∧ survey m mark ks n (answerTo k out w)

def horizon (m : Steps σ) (mark : MachineState σ → Prop) (ks : Saved) : Horizon (MachineState σ) :=
  ⟨survey m mark ks,route m ks,Detects m mark⟩

namespace survey
variable {m : Steps σ} {mark : MachineState σ → Prop}

theorem local_ (seen : Detects m mark n x) : survey m mark ks (count ks n) x := by
  cases ks
  · exact seen
  · exact .inl ⟨rfl,n,seen⟩

theorem prior (path : Route m i x y) (hit : survey m mark ks j y) : survey m mark ks (count ks i+j) x := by
  cases ks with
  | nil => exact Detects.after path hit
  | cons k ks =>
    simp only [count,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
    rcases hit with ⟨rfl,l,h⟩|⟨a,w,n,ran,rest⟩
    · exact .inl ⟨rfl,i+l,Detects.after path h⟩
    · exact .inr ⟨a,w,i+n,path.append ran,rest⟩

theorem divide (h : survey m mark ks n x) :
    (∃ i, Detects m mark i x ∧ ∀ a b v, Detects m mark b v → i = a+b → ∃ j, survey m mark ks j v ∧ n = count ks a+j) ∨
    (∃ i y, Route m i x y ∧ ended y ∧ ∀ a b v, Route m b v y → i = a+b → ∃ j, survey m mark ks j v ∧ n = count ks a+j) := by
  cases ks with
  | nil => exact .inl ⟨n,h,fun _ b _ seen size => ⟨b,seen,size⟩⟩
  | cons k ks =>
    rcases h with ⟨rfl,i,seen⟩|⟨a,w,i,ran,rest⟩
    · exact .inl ⟨i,seen,fun _ b _ hit _ => ⟨0,.inl ⟨rfl,b,hit⟩,rfl⟩⟩
    · exact .inr ⟨_,_,ran,True.intro,fun _ b _ hit _ => ⟨n,.inr ⟨a,w,b,hit,rest⟩,by simp [count]⟩⟩

theorem split (nonstop : ¬ended x) (h : survey m mark ks n x) :
    mark x ∨ ∃ y j, m.step x [] y ∧ survey m mark ks j y ∧ n = count ks 1+j := by
  rcases divide h with ⟨i,obs,k⟩|⟨i,y,path,stop,k⟩
  · rcases obs.first with seen|⟨a,b,t,r,e⟩
    · exact .inl seen
    · obtain ⟨j,seen,size⟩ := k 1 b a r (by omega)
      exact .inr ⟨a,j,t,seen,size⟩
  · obtain ⟨a,b,t,r,e⟩ := first (ks := []) nonstop path stop
    obtain ⟨j,seen,size⟩ := k 1 b a r e
    exact .inr ⟨a,j,t,seen,size⟩

theorem resume {w : World σ} {oracle : Provider.Oracle σ} :
    survey (activation p policy oracle calls) (SmallStep.flagged goal bad) (k::ks) n (.stop out w.1,w.2) ↔
      survey (activation p policy oracle calls) (SmallStep.flagged goal bad) ks n (answerTo k out w) := by
  constructor
  · rintro (⟨_,_,seen⟩|⟨stop,⟨mem,host⟩,j,path,tail⟩)
    · rcases seen.first with (h|h)|⟨_,_,t,_⟩ <;> contradiction
    · rcases w with ⟨m,a⟩
      unfold Route at path
      generalize eq : ([] : List Empty) = xs at path
      cases path with
      | nil => exact tail
      | cons h _ => cases h
  · exact fun h => .inr ⟨_,w,0,.nil,h⟩

end survey
end Nested

end Vive.Compiler.Correspondence.Lexical
