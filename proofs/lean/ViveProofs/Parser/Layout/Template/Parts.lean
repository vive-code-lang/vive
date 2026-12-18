-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Template

/-! Interpolation boundaries on located tokens. A hole consists of
    an identifier between adjacent braces. Its source width includes
    the braces, and all three tokens are on the same physical row. -/
namespace ViveProofs.Parser.Layout.Template
open Vive.Surface
open Vive.Surface.Frame.Template

def spelling (ts : Array Token) (i j : Nat) :=
  String.mk ((ts.extract i j).toList.flatMap (fun t => t.text.toList))

theorem spelling_join (ab : a ≤ b) (bc : b ≤ c) : spelling ts a c = spelling ts a b ++ spelling ts b c := by
  have eq := Array.extract_append_extract (as:=ts) (i:=a) (j:=b) (k:=c)
  rw [Nat.min_eq_left ab,Nat.max_eq_right bc] at eq
  unfold spelling
  rw [←eq,Array.toList_append,List.flatMap_append]
  rfl

theorem single (live : i < ts.size) : spelling ts i (i+1) = ts[i]!.text := by
  have head := List.drop_eq_getElem_cons (l:=ts.toList) live
  simp [spelling,head,getElem!_pos ts i live,show i+1-i=1 by omega]

/-- Width in the authored row, independent of substituted spellings. -/
def extent (ts : Array Token) (i j : Nat) := (ts.extract i j).toList.foldl (fun n t => n + t.width) 0

theorem extent_next (lo : i ≤ k) (live : k < ts.size) :
    extent ts i (k+1) = extent ts i k + ts[k]!.width := by
  have eq := Array.extract_append_extract (as:=ts) (i:=i) (j:=k) (k:=k+1)
  rw [Nat.min_eq_left lo,Nat.max_eq_right (by omega)] at eq
  have head := List.drop_eq_getElem_cons (l:=ts.toList) live
  unfold extent
  rw [←eq,Array.toList_append,List.foldl_append]
  simp [head,getElem!_pos ts k live,show k+1-k=1 by omega]

structure Touch (ts : Array Token) (i : Nat) : Prop where
  next : i+1 < ts.size
  line : ts[i+1]!.line = ts[i]!.line
  column : ts[i+1]!.column = ts[i]!.endColumn

theorem adjacent_iff : adjacent ts i = true ↔ Touch ts i := by
  unfold adjacent
  by_cases next : i+1 < ts.size
  · simp only [getElem?_pos ts (i+1) next,Option.any_some,Bool.and_eq_true,beq_iff_eq]
    rw [←getElem!_pos ts (i+1) next]
    exact ⟨fun ⟨line,col⟩ => ⟨next,line,col⟩,fun x => ⟨x.line,x.column⟩⟩
  · rw [getElem?_neg ts (i+1) next]
    exact ⟨fun bad => Bool.noConfusion bad,fun full => (next full.next).elim⟩

structure Hole (ts : Array Token) (i : Nat) : Prop where
  left : ts[i]!.text = "{"
  a : Touch ts i
  named : Vive.Source.validMember ts[i+1]!.text = true
  b : Touch ts (i+1)
  right : ts[i+2]!.text = "}"

theorem hole_iff : hole ts i = true ↔ Hole ts i := by
  simp only [hole,Bool.and_eq_true,beq_iff_eq,adjacent_iff,and_assoc]
  exact ⟨fun ⟨x,a,w,b,y⟩ => ⟨x,a,w,b,y⟩,fun ⟨x,a,w,b,y⟩ => ⟨x,a,w,b,y⟩⟩

theorem Hole.bound (h : Hole ts i) : i+3 ≤ ts.size := h.b.next

theorem Hole.spelled (h : Hole ts i) :
    spelling ts i (i+3) = "{" ++ ts[i+1]!.text ++ "}" := by
  have last := h.bound
  rw [spelling_join (b:=i+2) (by omega) (by omega),spelling_join (a:=i) (b:=i+1) (by omega) (by omega)]
  rw [single (i:=i) (by omega),single (i:=i+1) (by omega),single (i:=i+2) (by omega),h.left,h.right]

def Selection (ts : Array Token) (i : Nat) :=
  Hole ts i ∨ suppliedQuote ts[i]!

def Starts (ts : Array Token) (i : Nat) :=
  Selection ts i ∨ Touch ts i ∧ Selection ts (i+1) ∧ namePart Frame.placeName ts[i]!

def Follows (ts : Array Token) (i : Nat) :=
  Touch ts (i-1) ∧ (Selection ts i ∨ namePart (·.toSubstring.all nameChar) ts[i]!)

theorem starts_iff : starts ts i = true ↔ Starts ts i := by
  simp only [starts,Starts,selection,Selection,Bool.and_eq_true,Bool.or_eq_true,hole_iff,adjacent_iff,and_assoc]

theorem follows_iff : follows ts i = true ↔ Follows ts i := by
  simp only [follows,Follows,selection,Selection,Bool.and_eq_true,Bool.or_eq_true,hole_iff,adjacent_iff]

theorem Follows.live (f : Follows ts i) : i < ts.size := by have := f.1.next; omega

inductive Part (ts : Array Token) (i : Nat) : Nat → Prop
  | one (live : i < ts.size) (word : ¬Hole ts i) : Part ts i (i+1)
  | hole (has : Hole ts i) : Part ts i (i+3)

theorem Part.bounds (p : Part ts i j) : i < j ∧ j ≤ ts.size := by
  cases p with
  | one live => exact ⟨by omega,live⟩
  | hole h => exact ⟨by omega,h.bound⟩

theorem Part.exists_ (live : i < ts.size) : ∃ j, Part ts i j := by
  by_cases p : Vive.Surface.Frame.Template.hole ts i
  · exact ⟨_,.hole (hole_iff.mp p)⟩
  · exact ⟨_,.one live (mt hole_iff.mpr p)⟩

theorem Part.read (p : Part ts i j) (acc : String) : piece ts i acc id = (j, acc ++ spelling ts i j) := by
  cases p with
  | one live w => rw [piece,if_neg (mt hole_iff.mp w),single live,id_eq]
  | hole h => rw [piece,if_pos (hole_iff.mpr h),h.spelled]; simp [String.append_assoc]

theorem Part.touch (p : Part ts i j) (start : i ≤ k) (end_ : k+1 < j) : Touch ts k := by
  cases p with
  | one => omega
  | hole h =>
    have : k = i ∨ k = i+1 := by omega
    rcases this with rfl|rfl
    · exact h.a
    · exact h.b

end ViveProofs.Parser.Layout.Template
