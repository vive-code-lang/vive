-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Groups.Scope
import ViveProofs.CoreSyntax.Types.Expression

/-! Each named group in a parsed signature selects an original
    frame and a declared state. The schema-free shortcut of the
    production reader is reachable only for group-free signatures. -/
namespace ViveProofs.CoreSyntax.Schemas.Groups
open Vive.Source (Field Signature Module)
open Vive.FrameSyntax (Frame)
open Vive.Frontend.Layouts (usesGroups expandDeclaration expandModule)
open Header (bind_iff)

def Mention (s : Signature) (w : String) :=
  Field.group w ∈ s.entry ∨ (w ∈ s.ok.fields ++ s.err.fields ∧ marked '%' w)

theorem uses_iff : Uses s ↔ ∃ w, Mention s w := by
  unfold Uses Mention
  constructor
  · rintro (⟨w,h⟩ | ⟨w,h⟩)
    · exact ⟨w,.inl h⟩
    · exact ⟨w,.inr h⟩
  · rintro ⟨w,h | h⟩
    · exact .inl ⟨w,h⟩
    · exact .inr ⟨w,h⟩

theorem Mention.bound (h : Mention s w) (names) :
    Mention (s.bindFrames names) (Vive.Source.frameMarker names w) := by
  have uses : s.hasGroups := grouped_iff.mpr (uses_iff.mpr ⟨w,h⟩)
  by_cases empty : names.isEmpty
  · simpa [Signature.bindFrames,Vive.Source.frameMarker,empty] using h
  simp only [Signature.bindFrames,uses,empty,Bool.not_true,Bool.or_false,Bool.false_eq_true,if_false]
  rcases h with hit | ⟨hit,prefix_⟩
  · exact .inl (List.mem_map.mpr ⟨_,hit,rfl⟩)
  right
  refine ⟨?_,bound_marker.mpr prefix_⟩
  dsimp only
  rw [←List.map_append]
  exact List.mem_map_of_mem hit

def Free (ms : List Module) := ∀ m ∈ ms, ∀ d ∈ m.declarations.toList, ∀ p, d.procedure = some p → ¬Uses p.frame

theorem free_iff : usesGroups ms = false ↔ Free ms := by
  have all_ (d : Vive.Source.Declaration) :
      d.procedure.any (fun p => Vive.Frontend.Layouts.grouped p.frame) = false ↔
        ∀ p, d.procedure = some p → ¬Uses p.frame := by
    cases d.procedure <;> simp [←grouped_iff]
  simp only [usesGroups,Free,←Array.any_toList,List.any_eq_false,List.any_eq_true,not_exists,not_and,
    ←Bool.eq_false_iff,all_]

private theorem entry_use (e : Entry fs ns xs ys) (mem : Field.group w ∈ xs) (sigil : marked '%' w) : ∃ u, Chosen fs w u := by
  obtain ⟨_,parts,_⟩ := e
  obtain ⟨_,_,rule⟩ := parts.target mem
  rcases rule with ⟨u,yes,_⟩ | ⟨no,_⟩
  · exact ⟨u,yes⟩
  · contradiction

private theorem exit_use (e : Output fs who ns x y) (mem : w ∈ x.fields) (sigil : marked '%' w) : ∃ u, Chosen fs w u := by
  obtain ⟨_,⟨_,parts,_⟩,_⟩ := e
  obtain ⟨_,_,rule⟩ := parts.target mem
  rcases rule with ⟨u,yes,_⟩ | ⟨no,_⟩
  · exact ⟨u,yes⟩
  · contradiction

def References (fs : List Frame) (s : Signature) := ∀ w, Mention s w → ∃ u, Chosen fs w u

theorem Expansion.references (h : Expansion fs path p q ns) (valid : Fields p.frame) : References fs p.frame := by
  intro w mark
  rcases h with ⟨off,_⟩ | ⟨_,_,shape,_,row,yes,no,_⟩
  · exact False.elim (off (uses_iff.mpr ⟨w,mark⟩))
  rcases mark with m | ⟨mem,sign⟩
  · exact entry_use (Entry.of_parts shape row) m (valid _ m)
  · exact (List.mem_append.mp mem).elim (fun m => exit_use yes m sign) (fun m => exit_use no m sign)

def LocalRefs (fs : List Frame) (m : Module) (s : Signature) :=
  ∀ w, Mention s w → ∃ u, Chosen fs (Vive.Source.frameMarker (frameLabels m) w) u

private theorem expanded (schemas : Collection ms fs) (done : expandModule fs m = .ok n)
    (here : d ∈ m.declarations.toList) (sig : d.procedure = some p) (valid : Fields p.frame) : LocalRefs fs m p.frame := by
  obtain ⟨_,arr,_⟩ := bind_iff.mp done
  obtain ⟨_,_,decl⟩ := (Layouts.Matches.array (fun _ _ r => r) arr).target here
  unfold expandDeclaration at decl
  rw [sig] at decl
  obtain ⟨pair,ok,_⟩ := bind_iff.mp decl
  have read {α : Type} {x : Except String α} {f : String → String} {y : α} : x.mapError f = .ok y → x = .ok y := by
    cases x <;> simp [Except.mapError]
  exact fun _ h => ((groups_iff schemas).mp (read ok)).references (valid.bound _) _ (h.bound _)

def Covered (ms : List Module) (fs : List Frame) :=
  ∀ m ∈ ms, ∀ d ∈ m.declarations.toList, ∀ p, d.procedure = some p → Fields p.frame → LocalRefs fs m p.frame

theorem covered (read : Vive.Frontend.Layouts.resolve ms = .ok out) : ∃ fs, Collection ms fs ∧ Covered ms fs := by
  unfold Vive.Frontend.Layouts.resolve Vive.Frontend.Layouts.withLayouts at read
  obtain ⟨fs,discover,tail⟩ := bind_iff.mp read
  have c := frames_iff.mp discover
  refine ⟨fs,c,fun m file d decl p sig valid => ?_⟩
  split at tail
  · rename_i shortcut
    have off : usesGroups ms = false := by simpa using (Bool.and_eq_true_iff.mp shortcut).2
    exact fun w use_ => False.elim (free_iff.mp off _ file _ decl _ sig (uses_iff.mpr ⟨w,use_⟩))
  · obtain ⟨_,all_,_⟩ := bind_iff.mp tail
    obtain ⟨_,_,done⟩ := ((Types.each_iff _).mp all_).left file
    exact expanded c done decl sig valid

def Supported (ms : List Module) (m : Module) (s : Signature) := ∃ fs, Collection ms fs ∧ LocalRefs fs m s

theorem Supported.selected (s : Supported ms m frame) (ref : Mention frame word) :
    ∃ f state live, Origin ms f ∧ Ref (Vive.Source.frameMarker (frameLabels m) word) f.key state ∧ Selection f state live := by
  obtain ⟨_,schemas,refs⟩ := s
  obtain ⟨u,h⟩ := refs word ref
  obtain ⟨origin,_⟩ := h.original schemas
  obtain ⟨state,w,_,selection⟩ := h
  exact ⟨_,_,_,origin,w.1,selection⟩

theorem Supported.ungrouped (s : Supported ms m frame) (plain : Physical ms) : ¬Uses frame := by
  rintro need
  obtain ⟨w,mem⟩ := uses_iff.mp need
  obtain ⟨fs,set_,resolved⟩ := s
  have empty := Except.ok.inj ((frames_iff.mpr set_).symm.trans (physical_iff.mpr plain))
  obtain ⟨u,_,_,member,_⟩ := resolved w mem
  rw [empty] at member
  cases member

def Canonical (ms : List Module) := ∀ m ∈ ms, ∀ d ∈ m.declarations.toList, ∀ p, d.procedure = some p → Fields p.frame

theorem without_schemas (plain : Physical ms) (canonical : Canonical ms) :
    Vive.Frontend.Layouts.resolve ms = .ok out ↔ Free ms ∧ out = Vive.Frontend.Layouts.infer ms := by
  have empty := physical_iff.mpr plain
  constructor
  · intro done
    obtain ⟨fs,set_,refs⟩ := covered done
    have free : Free ms := by
      intro m mem d at_ p proc
      have ok : Supported ms m p.frame := ⟨fs,set_,refs _ mem _ at_ _ proc (canonical _ mem _ at_ _ proc)⟩
      exact ok.ungrouped plain
    exact ⟨free,Except.ok.inj (done.symm.trans (Layouts.Rules.physical empty (free_iff.mpr free)))⟩
  · rintro ⟨free,rfl⟩
    exact Layouts.Rules.physical empty (free_iff.mpr free)

end ViveProofs.CoreSyntax.Schemas.Groups
