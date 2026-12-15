-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Calls.Arguments
import ViveProofs.Parser.Layout.Lines
import ViveProofs.Parser.Layout.Calls.Header

/-! A step starting within square brackets copies the remaining cells.
    Elsewhere it copies a logical segment or inserts call delimiters. -/
namespace ViveProofs.Parser.Layout.Calls
open Vive.Surface
open Vive.Surface.Frame.Logical.Calls

/-- A plain statement spans one logical line. A frame test can introduce
    an inline transfer within that same line. -/
inductive Segment (ts : Array Token) (i : Nat) : Nat → Prop where
  | ordinary (row : Line ts i j) (test : (tested? ts i).isSome = false) : Segment ts i j
  | tested (row : Line ts i last) (test : (tested? ts i).isSome = true)
      (run : Run last (beforeTransfer ts) (i+1) j) : Segment ts i j

theorem Segment.bound (s : Segment ts i j) : j < ts.size := by
  cases s with
  | ordinary row _ => exact row.bound
  | tested row _ run => exact Nat.lt_of_le_of_lt run.bound row.bound

theorem Segment.start (s : Segment ts i j) (live : i+1 < ts.size) : i < j := by
  cases s with
  | ordinary row _ => exact row.progress live
  | tested _ _ run => exact run.start

theorem segment_iff (live : i+1 < ts.size) : segmentEnd ts i = j ↔ Segment ts i j := by
  unfold segmentEnd
  dsimp only
  have row := complete (ts:=ts) (i:=i) (by omega)
  constructor
  · cases h : (tested? ts i).isSome <;> simp only [Bool.false_eq_true,↓reduceIte]
    · rintro rfl; exact .ordinary row h
    · intro got; exact .tested row h ((through_iff (row.progress live)).mp got)
  · intro h
    cases h with
    | ordinary line test =>
      simp only [test,Bool.false_eq_true,↓reduceIte]
      exact row.unique line
    | tested line test run =>
      rw [test,if_pos rfl,row.unique line]
      exact (through_iff (line.progress live)).mpr run

private theorem listed_iff (row : Segment ts i j) (live : i+1 < ts.size) :
    inspect ts i j = some ins ↔ Listed ts i j ins :=
  inspect_iff (Nat.le_of_lt (row.start live)) (Nat.le_of_lt row.bound)

private theorem plain_iff (row : Segment ts i j) (live : i+1 < ts.size) :
    inspect ts i j = none ↔ ∀ ins, ¬Listed ts i j ins := by
  simp only [Option.eq_none_iff_forall_not_mem,Option.mem_def,listed_iff row live]

private theorem through_cells (ts : Array Token) (i : Nat) :
    through ts.size (fun k => (bracketSites ts)[k]?.getD false) i =
    through ts.size (fun k => depth ts k != 0) i := by
  rw [through.eq_1 ts.size _ i,through.eq_1 ts.size _ i]
  by_cases live : i < ts.size
  · simp only [sites ts i live]
    split
    · exact through_cells ts (i+1)
    · rfl
  · simp [live]
termination_by ts.size-i

inductive Step (ts : Array Token) (i : Nat) : Nat → Option Insert → Prop where
  | table (nested : depth ts i ≠ 0) (extent : Run ts.size (fun k => depth ts k != 0) (i+1) j) : Step ts i j none
  | plain (top : depth ts i = 0) (extent : Segment ts i j)
      (raw : ∀ ins, ¬Listed ts i j ins) : Step ts i j none
  | call (top : depth ts i = 0) (extent : Segment ts i j)
      (call : Listed ts i j ins) : Step ts i j (some ins)

theorem Step.bounds (x : Step ts i j edit) (live : i+1 < ts.size) : i < j ∧ j ≤ ts.size := by
  cases x with
  | table _ r => exact ⟨r.start,r.bound⟩
  | plain _ r | call _ r => have := r.start live; have := r.bound; omega

theorem Step.valid (x : Step ts i j (some ins)) : Listed ts i j ins := by
  cases x with | call _ _ h => exact h

theorem Step.exists_ (ts : Array Token) (live : i+1 < ts.size) : ∃ j edit, Step ts i j edit := by
  by_cases nested : depth ts i ≠ 0
  · exact ⟨_,_,.table nested ((through_iff (Nat.le_of_lt live)).mp rfl)⟩
  have no : depth ts i = 0 := by omega
  let j := segmentEnd ts i
  have run : Segment ts i j := (segment_iff live).mp rfl
  cases eq : inspect ts i j with
  | none => exact ⟨_,_,.plain no run ((plain_iff run live).mp eq)⟩
  | some ins => exact ⟨_,_,.call no run ((listed_iff run live).mp eq)⟩

theorem Step.advance (step : Step ts i j edit) (live : i+1 < ts.size) :
    walk ts i copied acc = match edit with
      | none => walk ts j copied acc
      | some ins => walk ts j ins.stop (ins.write ts copied acc) := by
  unfold walk
  rw [walk.go,if_pos live]
  dsimp only
  rw [sites ts i (by omega)]
  cases step with
  | table start run => rw [if_pos (bne_iff_ne.mpr start),through_cells,(through_iff (Nat.le_of_lt live)).mpr run]
  | plain raw extent plain =>
    simp only [raw,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
      (segment_iff live).mpr extent,(plain_iff extent live).mpr plain]
  | call raw extent here =>
    simp only [raw,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
      (segment_iff live).mpr extent,(listed_iff extent live).mpr here]

/-- Every segment starting inside brackets is copied verbatim. -/
theorem Step.inside (s : Step ts i j edit) (nested : 0 < depth ts i) : edit = none := by
  cases s with
  | table | plain => rfl
  | call top _ _ => omega

/-- A static header outside brackets stops at the next logical row,
    even if its separator comes from an earlier selection. -/
theorem static_header (word : ts[i]!.text = "static") (start : depth ts i = 0)
    (row : Line ts i j) : Step ts i j none := by
  have noTest : testHead? ts i = none := by simp [testHead?,word,guard]
  have raw : tested? ts i = none := by simp [tested?,noTest]
  refine .plain start (.ordinary row (by simp [raw])) ?_
  intro ins call
  have first := call.first
  simp [statement,raw,inlineStart,word] at first
  generalize ins.toGroup = g at first
  cases first with
  | names names =>
    have ordinary := names.ordinary
    simp [word,Frame.Logical.Calls.reserved,Std.HashSet.mem_iff_contains] at ordinary
  | call _ candidate =>
    obtain ⟨h,target,valid,_⟩ := candidate.lead
    have same : h = i := by simpa [Callee,permission,word] using target
    simp [Target,same,word,Frame.Logical.Calls.reserved,Std.HashSet.mem_iff_contains] at valid

end ViveProofs.Parser.Layout.Calls
