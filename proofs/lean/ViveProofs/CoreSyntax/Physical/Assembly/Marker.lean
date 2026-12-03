-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Assembly.Template

/-! Complete named operand recognition. Every reported name has a
    marker and a closing bracket in the original instruction. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core.Assembly (operands? name?)

theorem Marker.short (h : Marker cs rest) : rest.length < cs.length := by cases h <;> simp <;> omega

theorem template (src : List Char) (h : operands? src = some refs) : Template src refs := by
  by_cases head : ∃ part, Marker src part
  · obtain ⟨part,marker⟩ := head
    rw [marker.scan] at h
    obtain ⟨n,tail,_,rfl,valid,more,rfl⟩ := name_parts part h
    exact .named marker valid (template tail more)
  · by_cases escaped : ∃ cs, src = '%'::'%'::cs
    · obtain ⟨cs,rfl⟩ := escaped
      rw [operands?] at h
      exact .escape (template cs h)
    · cases src with
      | nil => cases h; exact .empty
      | cons c cs =>
        have skip : Skip (c::cs) := ⟨fun t e => escaped ⟨t,e⟩,head⟩
        rw [skip.scan] at h
        exact .skip skip (template cs h)
termination_by src.length
decreasing_by
  · have short := marker.short
    simp_all only [List.length_append,List.length_cons]
    omega
  · subst_vars; simp; omega
  · subst_vars; simp

theorem template_iff : operands? text = some names ↔ Template text names := ⟨template text,Template.read⟩

theorem unterminated (h : Marker cs rest) (missing : ']' ∉ rest) : operands? cs = none := by
  rw [h.scan]
  cases eq : name? rest [] with
  | none => rfl
  | some ns =>
    obtain ⟨_,_,_,rfl,_⟩ := name_parts rest eq
    exact (missing (by simp)).elim

def Written (name : String) (cs : List Char) :=
  ∃ before suffix rest, cs = before ++ suffix ∧ Marker suffix (name.toList ++ ']'::rest) ∧ ']' ∉ name.toList

private theorem Written.at (w : Written name cs) (pre : List Char) : Written name (pre ++ cs) := by
  obtain ⟨before,word,tail,rfl,m,v⟩ := w
  exact ⟨pre++before,word,tail,(List.append_assoc ..).symm,m,v⟩

theorem Template.written (h : Template text names) (uses : s ∈ names) : Written s text := by
  induction h with
  | empty => cases uses
  | @skip c _ _ _ _ ih => exact (ih uses).at [c]
  | escape _ ih => exact (ih uses).at ['%','%']
  | @named cs key tail _ mark valid _ ih =>
    rcases List.mem_cons.mp uses with rfl | later
    · exact ⟨[],_,_,rfl,mark,valid⟩
    · have found := (ih later).at (key ++ [']'])
      rw [List.append_assoc] at found
      cases mark with
      | bare => exact found.at ['%','[']
      | @qualified c _ _ => exact found.at ['%',c,'[']

end ViveProofs.CoreSyntax.Physical.Assembly
