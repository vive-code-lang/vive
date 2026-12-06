-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Calls.Arguments
import ViveProofs.Parser.Layout.Calls.Header

/-! A physical step either preserves a literal static table, copies
    one complete remaining row, or inserts call delimiters in that
    row. A named static family ends at its own row. -/
namespace ViveProofs.Parser.Layout.Calls
open Vive.Surface
open Vive.Surface.Frame.Logical.Calls

inductive Step (ts : Array Token) (i : Nat) : Nat → Option Insert → Prop where
  | table (start : Table ts i) (extent : Frame.Template.bracketEnd ts i 0 = j) : Step ts i j none
  | plain (no : ¬Table ts i) (extent : Run (ts.size-1) (Frame.Logical.Calls.segment ts i) (i+1) j)
      (raw : ∀ ins, ¬Listed ts i j ins) : Step ts i j none
  | call (no : ¬Table ts i) (extent : Run (ts.size-1) (Frame.Logical.Calls.segment ts i) (i+1) j)
      (call : Listed ts i j ins) : Step ts i j (some ins)

theorem Step.bounds (x : Step ts i j edit) (live : i+1 < ts.size) : i < j ∧ j ≤ ts.size := by
  cases x with
  | table _ r => rw [←r]; exact Frame.Template.bracket_bounds ts i 0 (by omega)
  | plain _ r | call _ r => have := r.start; have := r.bound; omega

theorem Step.valid (x : Step ts i j (some ins)) : Listed ts i j ins := by cases x; assumption

theorem Step.exists_ (ts : Array Token) (live : i+1 < ts.size) : ∃ j edit, Step ts i j edit := by
  by_cases table : literal ts i
  · exact ⟨_,_,.table (literal_iff.mp table) rfl⟩
  have no := mt literal_iff.mpr table
  let j := through (ts.size-1) (Frame.Logical.Calls.segment ts i) (i+1)
  have run : Run (ts.size-1) (Frame.Logical.Calls.segment ts i) (i+1) j := (through_iff (by omega)).mp rfl
  have lo := run.start
  have hi := run.bound
  cases eq : inspect ts i j with
  | none =>
    refine ⟨_,_,.plain no run ?_⟩
    intro ins call
    have yes := (inspect_iff (by omega) (by omega)).mpr call
    rw [eq] at yes
    contradiction
  | some ins => exact ⟨_,_,.call no run ((inspect_iff (by omega) (by omega)).mp eq)⟩

theorem Step.advance (step : Step ts i j edit) (live : i+1 < ts.size) :
    walk ts i copied acc = match edit with
      | none => walk ts j copied acc
      | some ins => walk ts j ins.stop (ins.write ts copied acc) := by
  rw [walk,if_pos live]
  cases step with
  | table start run => rw [if_pos (literal_iff.mpr start),run]
  | plain raw extent plain =>
    have lo := extent.start
    have hi := extent.bound
    have no : inspect ts i j = none := by
      cases eq : inspect ts i j with
      | none => rfl
      | some ins => exact (plain ins ((inspect_iff (by omega) (by omega)).mp eq)).elim
    rw [if_neg (mt literal_iff.mp raw),(through_iff (by omega)).mpr extent]
    simp only [no]
  | call raw extent here =>
    have lo := extent.start
    have hi := extent.bound
    rw [if_neg (mt literal_iff.mp raw),(through_iff (by omega)).mpr extent]
    simp only [(inspect_iff (by omega) (by omega)).mpr here]

/-- The named family spelling leaves the body at the next row ready
    for call normalization, including when it contains a subscript. -/
theorem named_source (word : ts[i]!.text = "static")
    (name : ts[afterBinderAt ts i+1]?.map Token.text ≠ some "[") (row : Run (ts.size-1) (sameLine ts i) (i+1) j) :
    Step ts i j none := by
  have raw : tested? ts i = none := by simp [tested?,word,guard]
  have unchanged : Frame.Logical.Calls.segment ts i = sameLine ts i := by funext k; simp [Frame.Logical.Calls.segment,inSegment,raw]
  rw [←unchanged] at row
  refine .plain (fun t => name t.source) row ?_
  intro ins call
  have first := call.first
  simp [statement,segmentStart?,raw,inlineStart,word] at first
  generalize ins.toGroup = g at first
  cases first with
  | names names =>
    have ordinary := names.ordinary
    simp [word,reserved] at ordinary
  | call _ candidate =>
    obtain ⟨h,target,valid,_⟩ := candidate.lead
    have same : h = i := by simpa [Callee,permission,word] using target
    simp [Target,same,word,reservedHead,reserved] at valid

theorem named_family (word : ts[i]!.text = "static") (one : ts[i+2]?.map Token.text ≠ some "(")
    (mark : ts[i+3]!.text = "in") (name : ts[i+4]?.map Token.text ≠ some "[") (row : Run (ts.size-1) (sameLine ts i) (i+1) j) :
    Step ts i j none := by
  exact named_source word (by rw [scalar one mark]; exact name) row

end ViveProofs.Parser.Layout.Calls
