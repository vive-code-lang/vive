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

private theorem indexed (env : TypeNames) (start : env.declaration (File.header line) = base)
    (kind : External base) (p : base.parseProcedure = .ok sig) :
    Published env line (env.declaration {base with procedure := some sig}) := by
  obtain ⟨k,m,tag⟩ := kind
  have stable : Names.Stable k := by simp at m; rcases m with rfl | rfl <;> simp [Names.Stable]
  have src := Names.stable_kind (d := File.header line) env rfl stable (start.symm ▸ tag)
  have back := start.symm.trans src
  rw [back] at p tag ⊢
  exact .indexed ⟨k,m,tag⟩ ((Header.declared_iff (d := File.header line) rfl).mp p)

theorem dispatch (clear : s.current = none) (step : State.header s env line = .ok t) : Dispatch env line s t := by
  unfold State.header at step
  dsimp only at step
  generalize start : env.declaration {header := line} = base at step
  split at step
  case h_1 | h_2 =>
    rename_i args words
    obtain ⟨p,read,done⟩ := bind_ok step
    cases done
    have kind : External base := ⟨_,by simp,congrArg List.head? words⟩
    have next := emit clear (indexed env start kind read)
    exact ⟨next.current,next.added⟩
  case h_3 =>
    rename_i args words
    obtain ⟨p,_,done⟩ := bind_ok step
    cases done
    refine ⟨?_,fun _ mem => .inl mem⟩
    intro d hit
    cases Option.some.inj hit
    have key := Names.kind (d := {base with procedure := some p}) env rfl (k := "proc") (congrArg List.head? words) (by simp)
    exact ⟨_,by simp,key⟩
  case h_4 =>
    rename_i name fields words
    obtain ⟨_,_,done⟩ := bind_ok step
    cases done
    refine ⟨?_,fun _ mem => .inl mem⟩
    intro _ hit
    cases Option.some.inj hit
    exact ⟨"frame",by simp,congrArg List.head? words⟩
  case h_5 | h_6 =>
    rename_i args words
    cases step
    refine ⟨?_,fun _ mem => .inl mem⟩
    intro _ hit
    cases Option.some.inj hit
    exact ⟨_,by simp,congrArg List.head? words⟩
  case h_7 =>
    cases step
    rename_i foreign method proc_ frame table_ asm_
    have no : ¬External base := by
      rintro ⟨k,m,tag⟩
      obtain ⟨_,eq⟩ := List.head?_eq_some_iff.mp tag
      simp at m; rcases m with rfl | rfl
      · exact method _ eq
      · exact foreign _ eq
    have pub : Published env line base := by rw [←start] at no ⊢; exact .raw no
    have next := emit clear pub
    exact ⟨next.current,next.added⟩

end ViveProofs.CoreSyntax.File.Immediate
