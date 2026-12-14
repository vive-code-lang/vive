-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Assembly.Template

/-! Complete named operand recognition. Every reported name has a
    marker and a closing bracket in the original instruction. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core.Assembly (operands? scanOperands)
open Text (Suffix)

theorem Marker.short (h : Marker cs rest) : rest.length < cs.length := by cases h <;> simp <;> omega

private theorem split_name (h : ']' ∈ cs) : ∃ name rest, cs = name ++ ']' :: rest ∧ ']' ∉ name := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    by_cases close : c = ']'
    · exact ⟨[],cs,by simp [close],by simp⟩
    · obtain ⟨a,b,rfl,plain⟩ := ih (by simpa [Ne.symm close] using h)
      exact ⟨c::a,b,rfl,by simp [Ne.symm close,plain]⟩

theorem template (h : Suffix s i cs) (read : scanOperands s ⟨i⟩ none names = some all) :
    ∃ rest, Template cs rest ∧ all = names.reverse ++ rest := by
  by_cases head : ∃ part, Marker cs part
  · obtain ⟨part,mark⟩ := head
    obtain ⟨_,input,start⟩ := mark.scan (names := names) h
    rw [start] at read
    have present : ']' ∈ part := by
      apply Decidable.byContradiction
      intro absent
      rw [unclosed input absent] at read
      cases read
    obtain ⟨key,tail,rfl,plain⟩ := split_name present
    obtain ⟨_,after,stop⟩ := read_name (names := names) input plain
    rw [stop] at read
    obtain ⟨_,next,eq⟩ := template after read
    exact ⟨_,.named mark plain next,by simpa [List.append_assoc] using eq⟩
  · by_cases pair : ∃ tail, cs = '%'::'%'::tail
    · obtain ⟨tail,rfl⟩ := pair
      rw [escaped h] at read
      obtain ⟨_,next,eq⟩ := template h.next_tail.next_tail read
      exact ⟨_,.escape next,eq⟩
    · cases cs with
      | nil =>
        rw [scanOperands,dif_neg (by rw [h.empty];simp)] at read
        exact ⟨[],.empty,by simpa using read.symm⟩
      | cons c rest =>
        have plain : Skip (c::rest) := ⟨fun t e => pair ⟨t,e⟩,head⟩
        rw [plain.scan h] at read
        obtain ⟨_,next,eq⟩ := template h.next_tail read
        exact ⟨_,.skip plain next,eq⟩
termination_by cs.length
decreasing_by
  · have := mark.short
    simp_all only [List.length_append,List.length_cons]
    omega
  · subst_vars; simp; omega
  · subst_vars; simp

theorem template_iff : operands? s = some names ↔ Template s.toList names := by
  constructor
  · intro h
    obtain ⟨_,read,rfl⟩ := template (Suffix.start s) h
    exact read
  · intro h
    exact h.read (names := []) (Suffix.start s)

theorem unterminated (h : Marker s.toList rest) (missing : ']' ∉ rest) : operands? s = none := by
  obtain ⟨_,input,start⟩ := h.scan (names := []) (Suffix.start s)
  exact start.trans (unclosed input missing)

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
