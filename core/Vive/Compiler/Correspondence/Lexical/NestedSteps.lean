-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Routes

/-! A route through suspended adapter frames consists of a complete
    local run in the active frame followed by a route through its
    saved continuations. Its length counts steps in the root frame. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference Region.Reference
namespace Nested
abbrev MachineState := Region.Reference.State
abbrev Saved := List Machine.Continuation
abbrev Steps (σ : Type) := Region.Machine Empty (MachineState σ)
def count (ks : Saved) (n : Nat) := if ks.isEmpty then n else 0

def route (m : Steps σ) : Saved → Nat → MachineState σ → MachineState σ → Prop
  | [],n,x,y => Region.Walk m.step n x [] y
  | k::ks,n,x,y => ∃ (out : Machine.Stop) (w : World σ) (i : Nat),
      Region.Walk m.step i x [] (.stop out w.1,w.2) ∧ route m ks n (answerTo k out w) y

theorem empty (xs : List Empty) : xs = [] := by cases xs with | nil => rfl | cons x _ => cases x

theorem prepend {m : Steps σ} (w : Region.Walk m.step i x [] y) (r : route m ks n y z) :
    route m ks (count ks i + n) x z := by
  cases ks with
  | nil => exact w.append r
  | cons k ks =>
    obtain ⟨out,v,j,path,tail⟩ := r
    simp only [count,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,Nat.zero_add]
    exact ⟨out,v,i+j,w.append path,tail⟩

private theorem waiting {m : Steps σ} (w : Region.Walk m.step n x tr y) (ne : x ≠ y) :
    ∃ a k, m.step x [] a ∧ Region.Walk m.step k a [] y ∧ n = k+1 := by
  cases w with
  | nil => exact (ne rfl).elim
  | cons st rest =>
    simp only [empty] at st rest
    exact ⟨_,_,st,rest,rfl⟩

theorem first {x : MachineState σ} {m : Steps σ} (active : ¬ ended x)
    (r : route m ks n x z) (stop : ended z) :
    ∃ a k, m.step x [] a ∧ route m ks k a z ∧ n = count ks 1 + k := by
  cases ks with
  | nil =>
    obtain ⟨a,k,s,w,rfl⟩ := waiting r (fun e => active (e.symm ▸ stop))
    exact ⟨a,k,s,w,by simp [count,Nat.add_comm]⟩
  | cons k ks =>
    obtain ⟨out,v,j,w,tail⟩ := r
    obtain ⟨a,l,s,w',_⟩ := waiting w (fun e => active (by rw [e]; exact True.intro))
    exact ⟨a,n,s,⟨out,v,l,w',tail⟩,by simp [count]⟩

theorem cut {m : Steps σ} (r : route m ks n x z) (stop : ended z) :
    ∃ i y, Region.Walk m.step i x [] y ∧ ended y ∧
      ∀ a b v, Region.Walk m.step b v [] y → i = a+b → ∃ j, route m ks j v z ∧ n = count ks a + j := by
  cases ks with
  | nil => exact ⟨n,z,r,stop,fun a b v path eq => ⟨b,path,eq⟩⟩
  | cons c cs =>
    obtain ⟨out,w,j,walk,rest⟩ := r
    exact ⟨_,_,walk,True.intro,fun a b v path _ => ⟨n,⟨out,w,b,path,rest⟩,by simp [count]⟩⟩

theorem count_mono (le : a ≤ b) : count ks a ≤ count ks b := by
  unfold count; split <;> omega

variable {σ : Type} {p : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ} {calls : Contract σ}

theorem leave {w : World σ} :
    route (activation p policy oracle calls) (k::ks) n (.stop out w.1,w.2) z ↔
      route (activation p policy oracle calls) ks n (answerTo k out w) z := by
  constructor
  · rintro ⟨stop,⟨mem,host⟩,j,path,tail⟩
    rcases w with ⟨m,a⟩
    generalize eq : ([] : List Empty) = xs at path
    cases path with
    | nil => exact tail
    | cons h _ => cases h
  · exact fun h => ⟨_,w,0,.nil,h⟩

end Nested

end Vive.Compiler.Correspondence.Lexical
