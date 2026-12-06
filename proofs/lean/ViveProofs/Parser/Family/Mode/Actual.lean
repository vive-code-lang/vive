-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Mode.Emission
import ViveProofs.Parser.Family.Block.Read

/-! The mode recorded for following declarations is precisely the
    last change made by an actual emitted template row. The source
    coordinates are the member index and the authored physical row. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (StaticBlock FamilyBody)
open Vive.Surface.Frame.Substitution (environment)
open Vive.Source (WordArithmetic)

namespace Mode

def Generated (path : String) (b : StaticBlock) (vs : Array String) (j : Nat) (m : WordArithmetic) :=
  ∃ out, b.body.expandRow path j (environment b.family.names vs) = .ok out ∧ Selects out.text m

def LastGenerated (path : String) (b : StaticBlock) (m : WordArithmetic) :=
  let vs := b.family.rows
  ∃ i j, ∃ h : i < vs.size, j < b.body.rows.size ∧ Generated path b vs[i] j m ∧
    ∀ k l, (hk : k < vs.size) → l < b.body.rows.size → Later i j k l → ∀ next_, ¬Generated path b vs[k] l next_

private theorem indented (sp : row.front.isWhitespace) :
    ¬ Selects (String.mk (rendered env (row : String).toList)) mode := by
  intro hit
  obtain ⟨_,eq,_⟩ := hit.1
  have starts : (rendered env row.toList).head? = some 'a' := congrArg List.head? eq
  obtain ⟨chars⟩ := row
  cases chars with
  | nil => cases sp
  | cons c tail =>
    have w : c.isWhitespace := sp
    have ignored : c ≠ '{' ∧ Diagnostics.Substitution.identifier c = false := by
      simp only [Char.isWhitespace,Bool.or_eq_true,decide_eq_true_eq] at w
      rcases w with ((rfl|rfl)|rfl)|rfl <;> decide
    have bad := leading starts
    simp [ignored.1,ignored.2] at bad

private theorem instruction (h : row.toList.takeWhile Diagnostics.Substitution.identifier = "instructions".toList)
    (absent : env.contains "instructions" = false) :
    ¬ Selects (String.mk (rendered env (row : String).toList)) mode := by
  intro hit
  obtain ⟨_,eq,_⟩ := hit.1
  have starts : (rendered env row.toList).head? = some 'a' := congrArg List.head? eq
  have head_ (xs : List Char) (p : "instructions".toList <+: xs) : xs.head? = some 'i' := by
    obtain ⟨_,rfl⟩ := p
    rfl
  have pre : "instructions".toList <+: row.toList :=
    ⟨row.toList.dropWhile Diagnostics.Substitution.identifier,by rw [← h]; exact List.takeWhile_append_dropWhile ..⟩
  have options := leading starts
  dsimp only at options
  rw [h] at options
  rcases options with brace | ⟨_,named|literal⟩
  · rw [head_ _ pre] at brace
    contradiction
  · change (env["instructions"]?).isSome at named
    simp [←Std.HashMap.contains_eq_isSome_getElem?,absent] at named
  · rw [head_ _ literal] at starts
    contradiction

theorem switch_generated (source : Block path lines first b) (live : j < b.body.rows.size) :
    Switch b vs b.body.rows[j] m ↔ Generated path b vs j m := by
  obtain ⟨_,_,_,body⟩ := source
  unfold Generated FamilyBody.expandRow
  rw [getElem!_pos b.body.rows j live]
  rw [← emission_iff (Assembly.aligned body live)]
  unfold Vive.Surface.Frame.Assembly.bindings Switch
  rw [getElem!_pos b.body.rows j live]
  split
  · rename_i h
    obtain ⟨head_,site⟩ := Bool.and_eq_true_iff.mp h
    have absent := (Bool.and_eq_true_iff.mp head_).2
    rw [←Text.drop_eq]
    rcases Bool.or_eq_true_iff.mp site with sp | named
    · exact iff_of_false (indented sp) (indented sp)
    · have word := beq_iff_eq.mp named
      exact iff_of_false (instruction word (by simpa using absent)) (instruction word (by simp))
  · rfl

theorem actual_iff (source : Block path lines start b) : b.arithmetic? = some m ↔ LastGenerated path b m := by
  rw [selected_iff]
  constructor
  · rintro ⟨i,j,hi,hj,hit,last⟩
    refine ⟨i,j,hi,hj,(switch_generated source hj).mp hit,?_⟩
    intro k l hk hl later item
    exact mt (switch_generated source hl).mpr (last k l hk hl later item)
  · rintro ⟨i,j,hi,hj,hit,last⟩
    refine ⟨i,j,hi,hj,(switch_generated source hj).mpr hit,?_⟩
    intro k l hk hl later item
    exact mt (switch_generated source hl).mp (last k l hk hl later item)

theorem Generated.origin (h : Generated path b vals j m) :
    ∃ out, b.body.expandRow path j (environment b.family.names vals) = .ok out ∧ Selects out.text m ∧
      out.origin.number = b.body.first + j + 1 := by
  obtain ⟨out,eq,mode⟩ := h
  exact ⟨out,eq,mode,(Assembly.origin eq).2⟩

end Mode

end ViveProofs.Parser.Family
