-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Names.Header

/-! Opening a declaration in a populated lexical environment.
    A procedure starts with a substituted signature, and a named
    frame opens with its original header. -/
namespace ViveProofs.CoreSyntax.File.Names
open Vive.Source
open Vive.Surface.Frame (TypeNames)

def Produced (types : TypeNames) (line : Line) (owner : Declaration) :=
  ∃ raw, Declared line raw ∧ types.declaration raw = owner

private theorem layout_proc (kind : ProcedureBlock (File.layout line)) : File.layout line = File.header line := by
  rcases layout_shape line with eq | ⟨name,fs,_,eq⟩
  · exact eq
  rw [eq] at kind
  simp [ProcedureBlock,Declaration.words,Line.words,Instruction.words] at kind

def Started (types : TypeNames) (line : Line) (owner : Declaration) :=
  (ProcedureBlock owner ∧ Produced types line owner) ∨ (FrameBlock owner ∧ owner = File.layout line)

theorem Started.empty (h : Started types line owner) : owner.body = #[] := by
  rcases h with ⟨_,raw,⟨p,rfl,_⟩,eq⟩ | ⟨_,rfl⟩
  · rw [←eq,body (d := annotated line p) types rfl]; rfl
  · rfl

theorem Started.procedure (h : Started types line owner) (proc : ProcedureBlock owner) : Produced types line owner := by
  rcases h with ⟨_,ok⟩ | ⟨f,_⟩
  · exact ok
  · have := f.head
    simp [ProcedureBlock,this] at proc

theorem Started.layout (h : Started types line owner) (f : FrameBlock owner) : owner = File.layout line := by
  rcases h with ⟨proc,_⟩ | ⟨_,ok⟩
  · simp [ProcedureBlock,f.head] at proc
  · exact ok

structure Admission (types : TypeNames) (line : Line) (s t : Blocks.State) : Prop where
  owner : ∀ d, t.current = some d → NamedBlock d → Started types line d
  members : ∀ d ∈ t.result.declarations.toList, NamedBlock d → d ∈ s.result.declarations.toList

private theorem published (clear : s.current = none) (other : ¬NamedBlock d) :
    Admission types line s (s.publish d) := by
  constructor
  · simp [Blocks.State.publish,clear]
  · intro n hit shape
    simp only [Blocks.State.publish,Array.push,List.concat_eq_append,List.mem_append,List.mem_singleton] at hit
    exact hit.resolve_right (fun eq => other (eq ▸ shape))

private theorem external {base : Declaration} (types : TypeNames) (p : Procedure) (w : base.words = k :: args)
    (kw : k ∈ ["method","extern"]) : ¬NamedBlock (types.declaration {base with procedure := some p}) := by
  have mark : ({base with procedure := some p} : Declaration).words.head? = some k := by
    change base.words.head? = some k
    simp [w]
  have known := signatureTag (d := {base with procedure := some p}) types rfl mark
  intro has
  have h := has.head
  simp only [known,Option.some.injEq] at h
  simp at kw
  rcases kw with rfl | rfl <;> simp at h

theorem admits (clear : s.current = none) (step : s.header types line = .ok t) : Admission types line s t := by
  unfold Blocks.State.header at step
  dsimp only at step
  rw [declaration_eq] at step
  generalize init : File.layout line = base at step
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
    have same : base = {header := line} := init.symm.trans (layout_proc (init.symm ▸ proc))
    rw [same] at step proc
    obtain ⟨p,parsed,done⟩ := Vive.Core.Result.bind_ok step
    cases done
    refine ⟨?_,fun _ mem _ => mem⟩
    intro _ hit _
    cases Option.some.inj hit
    refine .inl ⟨?_,annotated line p,⟨p,rfl,(Header.declared_iff rfl).mp parsed⟩,rfl⟩
    exact signatureTag (d := annotated line p) types rfl proc
  case h_4 =>
    rename_i n fs words
    have frame : FrameBlock base := ⟨n,fs,words⟩
    obtain ⟨_,_,done⟩ := Vive.Core.Result.bind_ok step
    cases done
    refine ⟨?_,fun _ mem _ => mem⟩
    intro _ hit _
    cases Option.some.inj hit
    exact .inr ⟨frame,init.symm⟩
  case h_5 =>
    rename_i args words
    obtain ⟨p,_,done⟩ := Vive.Core.Result.bind_ok step
    cases done
    refine ⟨?_,fun _ mem _ => mem⟩
    intro _ hit proc
    cases Option.some.inj hit
    have key := signatureTag (d := {base with procedure := some p}) types rfl (k := "asm") (congrArg List.head? words)
    have tag := proc.head
    simp only [Option.getD_none] at tag
    rw [key] at tag
    simp at tag
  case h_6 =>
    cases step
    rename_i foreign method proc_ layout asm_
    have other : ¬NamedBlock (types.declaration base) := by
      intro mark
      have none_ : base.procedure = none := by rw [←init]; rfl
      have stable := mark.head.elim (plain_kind types none_ (.inl rfl)) (plain_kind types none_ (.inr rfl))
      rw [stable] at mark
      rcases mark with proc | ⟨_,_,eq⟩
      · obtain ⟨_,h⟩ := List.head?_eq_some_iff.mp proc
        exact proc_ _ h
      · exact layout _ _ eq
    have pub := published (types := types) (line := line) clear other
    exact ⟨pub.owner,pub.members⟩

structure Opening (types : TypeNames) (line : Line) (s t : Blocks.State) : Prop where
  owner : ∀ d, t.current = some d → ProcedureBlock d → Produced types line d
  members : ∀ d ∈ t.result.declarations.toList, ProcedureBlock d → d ∈ s.result.declarations.toList

theorem opening (clear : s.current = none) (step : s.header types line = .ok t) : Opening types line s t := by
  obtain ⟨first,old⟩ := admits clear step
  exact ⟨fun d hit proc => (first d hit (.inl proc)).procedure proc,fun d mem proc => old d mem (.inl proc)⟩

end ViveProofs.CoreSyntax.File.Names
