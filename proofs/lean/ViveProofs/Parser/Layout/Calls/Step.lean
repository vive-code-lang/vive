-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Calls.Arguments
import ViveProofs.Parser.Layout.Lines
import ViveProofs.Parser.Layout.Calls.Header

/-! A logical step either preserves a literal static table, copies
    one complete remaining row, or inserts call delimiters in that
    row. A named static family ends at its own row. -/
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

/-- A row inside a bracketed selection supplies cells, even before
    substitution has identified the surrounding iteration. -/
def Placed (ts : Array Token) (i j : Nat) (ins : Insert) :=
  Listed ts i j ins ∧ (bracketSites ts).get[i]?.getD false = false

private abbrev placed? (ts : Array Token) (i j : Nat) :=
  (inspect ts i j).filter fun _ => !((bracketSites ts).get[i]?.getD false)

private theorem placed_iff (row : Segment ts i j) (live : i+1 < ts.size) :
    placed? ts i j = some ins ↔ Placed ts i j ins := by
  simp [placed?,Option.filter_eq_some,Placed,inspect_iff (Nat.le_of_lt (row.start live)) (Nat.le_of_lt row.bound)]

private theorem plain_iff (row : Segment ts i j) (live : i+1 < ts.size) :
    placed? ts i j = none ↔ ∀ ins, ¬Placed ts i j ins := by
  simp only [Option.eq_none_iff_forall_not_mem,Option.mem_def,placed_iff row live]

inductive Step (ts : Array Token) (i : Nat) : Nat → Option Insert → Prop where
  | table (start : Table ts i) (extent : Frame.Template.bracketEnd ts i 0 = j) : Step ts i j none
  | plain (no : ¬Table ts i) (extent : Segment ts i j)
      (raw : ∀ ins, ¬Placed ts i j ins) : Step ts i j none
  | call (no : ¬Table ts i) (extent : Segment ts i j)
      (call : Placed ts i j ins) : Step ts i j (some ins)

theorem Step.bounds (x : Step ts i j edit) (live : i+1 < ts.size) : i < j ∧ j ≤ ts.size := by
  cases x with
  | table _ r => rw [←r]; exact Frame.Template.bracket_bounds ts i 0 (by omega)
  | plain _ r | call _ r => have := r.start live; have := r.bound; omega

theorem Step.valid (x : Step ts i j (some ins)) : Listed ts i j ins := by
  cases x with | call _ _ h => exact h.1

theorem Step.exists_ (ts : Array Token) (live : i+1 < ts.size) : ∃ j edit, Step ts i j edit := by
  by_cases table : literal ts i
  · exact ⟨_,_,.table (literal_iff.mp table) rfl⟩
  have no := mt literal_iff.mpr table
  let j := segmentEnd ts i
  have run : Segment ts i j := (segment_iff live).mp rfl
  cases eq : placed? ts i j with
  | none => exact ⟨_,_,.plain no run ((plain_iff run live).mp eq)⟩
  | some ins => exact ⟨_,_,.call no run ((placed_iff run live).mp eq)⟩

theorem Step.advance (step : Step ts i j edit) (live : i+1 < ts.size) :
    walk ts i copied acc = match edit with
      | none => walk ts j copied acc
      | some ins => walk ts j ins.stop (ins.write ts copied acc) := by
  unfold walk
  rw [walk.go,if_pos live]
  cases step with
  | table start run => rw [if_pos (literal_iff.mpr start),run]
  | plain raw extent plain =>
    simp only [if_neg (mt literal_iff.mp raw),(segment_iff live).mpr extent,(plain_iff extent live).mpr plain]
  | call raw extent here =>
    simp only [if_neg (mt literal_iff.mp raw),(segment_iff live).mpr extent,(placed_iff extent live).mpr here]

/-- The named family spelling leaves the body at the next row ready
    for call normalization, including when it contains a subscript. -/
theorem named_source (word : ts[i]!.text = "static")
    (name : ts[afterBinderAt ts i+1]?.map Token.text ≠ some "[") (row : Line ts i j) :
    Step ts i j none := by
  have noTest : testHead? ts i = none := by simp [testHead?,word,guard]
  have raw : tested? ts i = none := by simp [tested?,noTest]
  refine .plain (fun t => name t.source) (.ordinary row (by simp [raw])) ?_
  intro ins call
  have first := call.1.first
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

theorem named_family (word : ts[i]!.text = "static") (one : ts[i+2]?.map Token.text ≠ some "(")
    (ready : ¬nameFollows ts[i+2]!) (mark : ts[i+3]!.text = "in") (name : ts[i+4]?.map Token.text ≠ some "[") (row : Line ts i j) :
    Step ts i j none := by
  exact named_source word (by rw [scalar one ready mark]; exact name) row

end ViveProofs.Parser.Layout.Calls
