-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Immediate.Published

/-! An opening step either starts a physical block or adds one
    directly published declaration to the end of the module. -/
namespace ViveProofs.CoreSyntax.File.Immediate
open Vive.Source (Declaration Line Procedure)
open Vive.Source.Blocks (State)
open Vive.Surface.Frame (TypeNames)
open Vive.Core.Result (bind_ok)

structure Dispatch (env : TypeNames) (line : Line) (s t : State) : Prop where
  current : ∀ d, t.current = some d → Block d
  added : ∀ d ∈ t.result.declarations.toList, d ∈ s.result.declarations.toList ∨ Published env line d

private theorem emit (clear : s.current = none) (p : Published env line decl) :
    Dispatch env line s (s.publish decl) := by
  constructor
  · simp [State.publish,clear]
  · intro d mem
    simp only [State.publish,Array.push,List.concat_eq_append,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact .inl old
    · exact .inr p

theorem dispatch (clear : s.current = none) (step : State.header s env line = .ok t) : Dispatch env line s t := by
  unfold State.header at step
  dsimp only at step
  rw [declaration_eq] at step
  generalize start : File.layout line = base at step
  have bare (other : ¬FrameBlock base) : File.header line = base := by
    rcases layout_shape line with raw | ⟨n,fs,_,eq⟩
    · rwa [raw] at start
    exact (other (start ▸ ⟨n,fs,by rw [eq];rfl⟩)).elim
  split at step
  case h_1 | h_2 =>
    rename_i args words
    obtain ⟨p,read,done⟩ := bind_ok step
    cases done
    have kind : External base := ⟨_,by simp,congrArg List.head? words⟩
    have raw := bare (by rintro ⟨_,_,eq⟩; simp [words] at eq)
    rw [←raw] at read kind ⊢
    have next := emit clear (.indexed (types := env) kind ((Header.declared_iff rfl).mp read))
    exact ⟨next.current,next.added⟩
  case h_3 | h_5 =>
    rename_i args words
    obtain ⟨p,_,done⟩ := bind_ok step
    cases done
    refine ⟨?_,fun _ mem => .inl mem⟩
    intro d hit
    cases Option.some.inj hit
    have key := Names.signatureTag (d := {base with procedure := some p}) env rfl (congrArg List.head? words)
    exact ⟨_,by simp,key⟩
  case h_4 =>
    rename_i name fields words
    obtain ⟨_,_,done⟩ := bind_ok step
    cases done
    refine ⟨?_,fun _ mem => .inl mem⟩
    intro _ hit
    cases Option.some.inj hit
    exact ⟨"frame",by simp,congrArg List.head? words⟩
  case h_6 =>
    cases step
    rename_i foreign method proc_ frame asm_
    have no : ¬External (env.declaration base) := by
      rintro ⟨k,m,tag⟩
      have stable : Names.Stable k := by simp at m; rcases m with rfl | rfl <;> simp [Names.Stable]
      rw [Names.stable_kind env (by rw [←start]; rfl) stable tag] at tag
      obtain ⟨_,eq⟩ := List.head?_eq_some_iff.mp tag
      simp at m; rcases m with rfl | rfl
      · exact method _ eq
      · exact foreign _ eq
    have raw := bare (by rintro ⟨n,fs,eq⟩; exact frame n fs eq)
    have pub : Published env line (env.declaration base) := by rw [←raw] at no ⊢; exact .raw no
    have next := emit clear pub
    exact ⟨next.current,next.added⟩

end ViveProofs.CoreSyntax.File.Immediate
