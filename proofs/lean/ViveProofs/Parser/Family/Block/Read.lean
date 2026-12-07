-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Block.Capture
import ViveProofs.Parser.Family.Whole

/-! A module-level static family takes its parameters and selected
    rows from the complete token stream of a bounded header. The
    maximal indented template follows immediately. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

def Block (path : String) (lines : Array String) (start : Nat) (b : Frame.StaticBlock)
    (scope : Option Frame.Family.Scope := none) :=
  ∃ ts, Block.Capture path lines start ts b.body.first ∧ Whole (Header scope) path ts b.family ∧ Body lines b.body.first b.body

namespace Block

theorem read_iff (live : start < lines.size) :
    Frame.StaticBlock.read path lines start scope = .ok b ↔ Block path lines start b scope := by
  unfold Frame.StaticBlock.read
  constructor
  · intro success
    cases got : Frame.StaticBlock.header path lines start with
    | error => simp [got,bind,Except.bind] at success
    | ok pair =>
      obtain ⟨ts,first⟩ := pair
      have cap := (capture_iff live).mp got
      have term := (cap.scan live).terminal
      cases read : Pass.finish (Frame.familyHeader scope <* expect "<eof>") {path,tokens:=ts} with
      | error => simp [got,read,bind,Except.bind] at success
      | ok picked =>
        obtain ⟨f,t⟩ := picked
        have header := (whole_header term).mp ⟨t,read⟩
        cases rows : Frame.FamilyBody.read path lines first with
        | error => simp [got,read,rows,bind,Except.bind] at success
        | ok part =>
          have region := Body.read_iff.mp rows
          simp only [got,read,rows,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at success
          subst b
          rw [←region.1] at cap region
          exact ⟨ts,cap,header,region⟩
  · rintro ⟨ts,cap,header,region⟩
    obtain ⟨u,read⟩ := (whole_header (cap.scan live).terminal).mpr header
    simp only [(capture_iff live).mpr cap,read,(Body.read_iff (path:=path)).mpr region,bind,Except.bind]
    rfl

theorem bounds (h : Block path lines start b scope) (live : start < lines.size) :
    start < b.body.first ∧ b.body.first < b.body.stop ∧ b.body.stop ≤ lines.size := by
  obtain ⟨_,cap,_,body⟩ := h
  exact ⟨(cap.range live).1,body.bounds.2⟩

theorem width (h : Block path lines start b scope) (row : xs ∈ b.family.rows.toList) : xs.size = b.family.names.size := by
  obtain ⟨_,_,⟨_,header,_⟩,_⟩ := h
  exact header.width row

theorem source_header (h : Block path lines start b scope) (live : start < lines.size) :
    ∃ ts, Scanned path (source lines start b.body.first) (start+1) ts ∧ Whole (Header scope) path ts b.family := by
  obtain ⟨ts,cap,header,_⟩ := h
  exact ⟨ts,cap.scan live,header⟩

end Block

end ViveProofs.Parser.Family
