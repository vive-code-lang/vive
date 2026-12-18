-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Output.Index
import ViveProofs.CoreSyntax.Composition.Partition

/-! The authored member sequence retains the production template
    rows after removal of the common indentation. Each selection
    emits a same-sized copy, so an interval can be indexed at the
    same relative offset in each copy. -/
namespace ViveProofs.CoreSyntax.Composition.Template
open Vive.Surface.Frame (StaticBlock ExpandedRow FamilyBody)
open Vive.Surface.Frame.FamilyOutput (selected Buffer)
open Parser.Family.Output (Selection SelectedRow selected_iff)

def raw (b : StaticBlock) := b.body.rows.toList.map (·.drop b.body.indent)
def parts (b : StaticBlock) := partition (raw b)

theorem raw_eq {rows : Array String} (block : Parser.Family.Block path rows start b) :
    raw b = (rows.extract b.body.first b.body.stop).toList.map
      (fun r => (Vive.Surface.Frame.FamilyBody.visible b.body.indent r).drop b.body.indent) := by
  obtain ⟨_,_,_,body⟩ := block
  unfold raw
  rw [body.2.2.2.1,Array.toList_map,List.map_map]
  rfl

theorem parts_eq (b : StaticBlock) : (parts b).flatMap Part.source = raw b := partition_rows _

def emit (path : String) (b : StaticBlock) := (selected path b #[]).map (·.toList)

theorem emit_iff : emit path b = .ok out ↔ Selection path b out := by
  unfold emit
  constructor
  · intro run
    cases e : selected path b #[] with
    | error => rw [e] at run; cases run
    | ok buf =>
      obtain ⟨_,h,written⟩ := selected_iff.mp e
      rw [e] at run
      cases Except.ok.inj run
      change Selection path b buf.toList
      exact written.symm ▸ h
  · intro sel
    have flow := Parser.Family.Output.flow_iff.mp (rfl : List.foldl Array.push #[] out = _)
    rw [selected_iff.mpr ⟨_,sel,flow⟩]
    exact congrArg Except.ok flow

def slice (xs : List α) (first size : Nat) := (xs.drop first).take size

def picked (b : StaticBlock) (output : List ExpandedRow) (member at_ size : Nat) :=
  slice output (member*Parser.Family.Output.width b+1 + at_) size

theorem picked_at (copy : Selection path b out) (row : b.family.rows[i]? = some v)
    (span : at_ + n ≤ b.body.rows.size) (live : j < n) :
    ∃ r, (picked b out i at_ n)[j]? = some r ∧ SelectedRow path b v (at_+j) r ∧
      r.origin.number = b.body.first+at_+j+1 := by
  obtain ⟨r,hit,render⟩ := Parser.Family.Output.Copies.at copy (i:=i) (v:=v) (by simpa using row) (show at_+j < b.body.rows.size by omega)
  exact ⟨r,by simpa [picked,slice,live,Nat.add_assoc] using hit,render,by simpa [Nat.add_assoc] using render.origin.2⟩

end ViveProofs.CoreSyntax.Composition.Template
