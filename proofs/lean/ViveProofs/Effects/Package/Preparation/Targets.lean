-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.LocalUnits
import ViveProofs.Effects.Package.Names
import Vive.Core.Result

/-! Physical redirection keys come exclusively from encoded local
    file symbols. Generated numeric keys contain a reserved marker. -/
namespace ViveProofs.Effects.Package.Preparation
open Vive.Surface
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)
open Std (HashMap)

theorem physical_dollar_free (parts : List String) : '$' ∉ (physicalName parts).toList := by
  rw [physical_parts,List.mem_append]
  rintro (head|tail)
  · exact (by decide : '$' ∉ "mixed".toList) head
  rcases segment_char tail with e|h
  · cases e
  · exact (by decide : '$' ∉ "0123456789abcdef".toList) h

theorem member_dollar_free (p m n) : '$' ∉ (memberName p m n).toList := physical_dollar_free _

def FileSymbol (n : String) := ∃ m path name, n = unitSymbol m path name

def Targets (table : HashMap String String) := ∀ n ∈ table, FileSymbol n

private theorem bind_frames {imports : List (Decl × String)} (start : LocalUnits.Bindings) (ok : Targets start.targets) :
    Targets (imports.foldl (LocalUnits.bindFrame m path) start).targets := by
  induction imports generalizing start with
  | nil => exact ok
  | cons entry imports ih =>
    apply ih
    intro n seen
    rcases HashMap.mem_insert.mp seen with hit|old
    · exact ⟨m,path,entry.1.name.text,(eq_of_beq hit).symm⟩
    · exact ok n old

theorem binding_targets (holds : Targets initial) : Targets (LocalUnits.bindings m path frameCalls initial).targets := by
  rw [LocalUnits.bindings,←Array.foldl_toList]
  apply bind_frames
  exact holds

private theorem appended (before : Targets acc.targets) (pass : LocalUnits.append inputs env deps acc unit = .ok out) :
    Targets out.targets := by
  unfold LocalUnits.append at pass
  split at pass
  · obtain ⟨_,_,pass⟩ := bind_ok pass
    obtain ⟨_,_,pass⟩ := bind_ok pass
    obtain ⟨_,_,pass⟩ := bind_ok pass
    obtain ⟨_,_,pass⟩ := bind_ok pass
    cases pass
    exact binding_targets before
  · cases pass; exact before

private theorem target_list {files : List InputFile} (before : Targets acc.targets)
    (ok : files.foldlM (LocalUnits.append inputs env deps) acc = .ok out) : Targets out.targets := by
  induction files generalizing acc with
  | nil => cases ok; exact before
  | cons x xs ih =>
    obtain ⟨_,read,ok⟩ := bind_ok ok
    exact ih (appended before read) ok

theorem local_targets (ok : LocalUnits.load inputs env deps required = .ok out) : Targets out.targets := by
  rw [LocalUnits.load,←Array.foldlM_toList] at ok
  exact target_list (by simp [Targets]) ok

theorem Targets.dollar_free (h : Targets table) (mem : n ∈ table) : '$' ∉ n.toList := by
  obtain ⟨_,_,_,rfl⟩ := h _ mem
  exact physical_dollar_free _

theorem Targets.reserved {n : String} (h : Targets table) (mark : '$' ∈ n.toList) : table[n]? = none :=
  HashMap.getElem?_eq_none fun hit => h.dollar_free hit mark

end ViveProofs.Effects.Package.Preparation
