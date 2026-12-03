-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Names.Header

/-! Opening a declaration in a populated lexical environment.
    A procedure starts with the authored header and the scope
    substitution. Immediately published signatures have other kinds. -/
namespace ViveProofs.CoreSyntax.File.Names
open Vive.Source
open Vive.Surface.Frame (TypeNames)

structure Opening (types : TypeNames) (line : Line) (s t : Blocks.State) : Prop where
  owner : ∀ d, t.current = some d → ProcedureBlock d →
    ∃ raw, Declared line raw ∧ types.declaration raw = d
  members : ∀ d ∈ t.result.declarations.toList, ProcedureBlock d → d ∈ s.result.declarations.toList

private theorem published (clear : s.current = none) (notProc : ¬ProcedureBlock d) :
    Opening types line s (s.publish d) := by
  constructor
  · simp [Blocks.State.publish,clear]
  · intro n hit proc
    simp only [Blocks.State.publish,Array.push,List.concat_eq_append,List.mem_append,List.mem_singleton] at hit
    exact hit.resolve_right (fun eq => notProc (eq ▸ proc))

private theorem external {base : Declaration} (types : TypeNames) (p : Procedure) (w : base.words = k :: args)
    (kw : k ∈ ["method","foreign"]) : ¬ProcedureBlock (types.declaration {base with procedure := some p}) := by
  have mark : ({base with procedure := some p} : Declaration).words.head? = some k := by
    change base.words.head? = some k
    simp [w]
  have know := kind (d := {base with procedure := some p}) types rfl mark (List.mem_cons_of_mem _ kw)
  simp [ProcedureBlock,know]
  simp at kw
  rcases kw with rfl | rfl <;> decide

theorem opening (clear : s.current = none) (step : s.header types line = .ok t) : Opening types line s t := by
  unfold Blocks.State.header at step
  dsimp only at step
  generalize init : types.declaration {header := line} = base at step
  split at step
  case h_1 | h_2 =>
    rename_i args words
    obtain ⟨p,_,done⟩ := Vive.Core.Result.bind_ok step
    cases done
    have pub := published (types := types) (line := line) clear (external types p words (by simp))
    exact ⟨pub.owner,pub.members⟩
  case h_3 =>
    rename_i args words
    have proc : ProcedureBlock base := by simp [ProcedureBlock,words]
    have same : base = {header := line} := init.symm.trans (plain_header types rfl (init ▸ proc))
    rw [same] at step
    obtain ⟨p,parsed,done⟩ := Vive.Core.Result.bind_ok step
    cases done
    refine ⟨fun _ hit _ => ⟨annotated line p,⟨p,rfl,(Header.declared_iff rfl).mp parsed⟩,Option.some.inj hit⟩,?_⟩
    exact fun _ mem _ => mem
  case h_4 =>
    obtain ⟨_,_,done⟩ := Vive.Core.Result.bind_ok step
    cases done
    refine ⟨?_,fun _ mem _ => mem⟩
    intro _ hit proc
    cases Option.some.inj hit
    simp_all [ProcedureBlock]
  case h_5 | h_6 =>
    cases step
    refine ⟨?_,fun _ mem _ => mem⟩
    intro _ hit proc
    cases Option.some.inj hit
    simp_all [ProcedureBlock]
  case h_7 =>
    cases step
    have other : ¬ProcedureBlock base := by
      unfold ProcedureBlock
      cases eq : base.words <;> simp_all
    have pub := published (types := types) (line := line) clear other
    exact ⟨pub.owner,pub.members⟩

end ViveProofs.CoreSyntax.File.Names

