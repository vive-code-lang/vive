-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Comments.Text

/-! Pointwise effect of the template view. A scalar within a selected
    range becomes a space, except for LF. Every other scalar retains
    its exact spelling at its original scalar index. -/
namespace ViveProofs.CoreSyntax.Comments
open Text (width)
open Vive.Surface.Lexer (BlockRange)
open Vive.Source.Comments (blank inspect)

def InRange (spans : List BlockRange) (pos : Nat) := ∃ r ∈ spans, r.first ≤ pos ∧ pos < r.stop

instance : Decidable (InRange spans pos) := by unfold InRange; infer_instance

def shownAt (ranges : List BlockRange) (pos : Nat) (c : Char) := if InRange ranges pos then blank c else c

private def draw (f : Nat → Char → Char) (pos : Nat) : List Char → List Char
  | [] => []
  | c::cs => f pos c :: draw f (pos+c.utf8Size) cs

private theorem draws (f pos xs ys) :
    draw f pos (xs++ys) = draw f pos xs ++ draw f (pos+width xs) ys := by
  induction xs generalizing pos <;> simp [draw, *,Nat.add_assoc]

private theorem same (pos xs) (h : ∀ k, pos ≤ k → k < pos+width xs → f k = g k) :
    draw f pos xs = draw g pos xs := by
  induction xs generalizing pos with
  | nil => rfl
  | cons c cs ih =>
    have := c.utf8Size_pos
    rw [Text.width_cons] at h
    simp only [draw,h pos (by omega) (by omega)]
    exact congrArg _ (ih _ fun k a b => h k (by omega) (by omega))

private theorem uniform (pos xs f) : draw (fun _ => f) pos xs = xs.map f := by
  induction xs generalizing pos <;> simp [draw, *]

private theorem starts (render : Render pos ranges xs ys) (mem : r ∈ ranges) : pos ≤ r.first := by
  induction render with
  | tail => cases mem
  | mask first stop _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · omega
    · have := ih rest
      omega

private theorem pointwise (h : Render pos ranges xs ys) : draw (shownAt ranges) pos xs = ys := by
  induction h with
  | tail =>
    have ident : shownAt [] = fun _ c => c := by funext; simp [shownAt,InRange]
    simp [ident,uniform]
  | @mask pos gap piece rest spans _ span first stop _ tail ih =>
    rw [draws,←first,draws,←stop]
    have plain : draw (shownAt (span::spans)) pos gap = gap := by
      rw [same (g:=fun _ c => c) pos gap,uniform,List.map_id']
      intro k _ top
      have no : ¬InRange (span::spans) k := by
        rintro ⟨r,mem,left,_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · omega
        · have := starts tail mem; omega
      funext c
      exact if_neg no
    have covered : draw (shownAt (span::spans)) span.first piece = piece.map blank := by
      rw [same (g:=fun _ => blank) span.first piece,uniform]
      intro k lo hi
      have inside : InRange (span::spans) k := ⟨span,.head _,lo,by omega⟩
      funext c
      exact if_pos inside
    have after_ : draw (shownAt (span::spans)) span.stop rest = draw (shownAt spans) span.stop rest := by
      apply same
      intro k lo _
      have past : ¬k < span.stop := by omega
      funext c
      simp [shownAt,InRange,past]
    rw [plain,covered,after_,ih]

theorem Render.length (h : Render pos ranges src out) : out.length = src.length := by
  induction h <;> simp_all

theorem Render.breaks (h : Render pos ranges src out) :
    out.map (· == '\n') = src.map (· == '\n') := by
  have eq : (fun c => c == '\n') ∘ blank = fun c => c == '\n' := by
    funext c
    by_cases lf : c = '\n' <;> simp [blank,lf]
  induction h <;> simp_all

private theorem draw_length (f pos xs) : (draw f pos xs).length = xs.length := by
  induction xs generalizing pos <;> simp [draw, *]

theorem Render.at (h : Render pos ranges (before++c::rest) output) :
    output[before.length]? = some (shownAt ranges (pos+width before) c) := by
  rw [←pointwise h,draws,List.getElem?_append_right (by simp [draw_length])]
  simp [draw_length,draw]

theorem view (s : String) : Render 0 (Vive.Source.Comments.inspect s).blocks.toList s.toList
    ((Vive.Source.Comments.inspect s).templateText s).toList := by
  obtain ⟨_,items,h⟩ := (templateText_iff (src:=s)).mp rfl
  rwa [inventory_iff.mpr items]

theorem coordinates (s : String) :
    let text := (Vive.Source.Comments.inspect s).templateText s
    text.length = s.length ∧ text.toList.map (· == '\n') = s.toList.map (· == '\n') :=
  ⟨(view s).length,(view s).breaks⟩

theorem scalar (input : s.toList = before ++ c :: rest) :
    ((Vive.Source.Comments.inspect s).templateText s).toList[before.length]? =
      some (shownAt (Vive.Source.Comments.inspect s).blocks.toList (width before) c) := by
  have spec := view s
  rw [input] at spec
  simpa using spec.at

end ViveProofs.CoreSyntax.Comments
