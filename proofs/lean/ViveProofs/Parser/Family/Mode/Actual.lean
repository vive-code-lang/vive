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

theorem switch_generated (source : Block path lines first b) (live : j < b.body.rows.size) :
    Switch b vs b.body.rows[j] m ↔ Generated path b vs j m := by
  obtain ⟨_,_,_,body⟩ := source
  unfold Generated FamilyBody.expandRow
  rw [getElem!_pos b.body.rows j live]
  exact emission_iff (Assembly.aligned body live)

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
