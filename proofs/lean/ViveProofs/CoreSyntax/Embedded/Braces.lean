-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Embedded.Marker

/-! The exact span through the matching brace. The scalar grammar
    advances by a maximal Surface lexeme, whitespace or comment.
    Nesting changes only for a visible brace token. -/
namespace ViveProofs.CoreSyntax.Embedded
open Text (Suffix width)
open Vive.Source.Braced (close nest Point)
open Vive.Surface (Site)
open Grammar.Lexer (select advance Longest)

/-- Starting at depth d, consume the prefix through the matching
    brace. The unconsumed suffix starts immediately after it. -/
inductive Braces (mode : Bool) : Nat → List Char → List Char → List Char → Prop where
  | done : Braces mode 0 src [] src
  | span (best : Longest ((select mode c cs).form mode c) (c::cs) piece rest) (live : piece ≠ [])
      (more : Braces mode (afterDepth (d+1) (select mode c cs) piece) rest body tail) :
      Braces mode (d+1) (c::cs) (piece ++ body) tail

theorem Braces.split (h : Braces mode depth src body tail) : src = body ++ tail := by
  induction h with
  | done => rfl
  | span best _ _ ih => rw [best.split,ih,List.append_assoc]

theorem Braces.empty (h : Braces mode depth src body tail) : body = [] ↔ depth = 0 := by
  cases h with
  | done => simp
  | span _ live => simp [live]

theorem Braces.last (h : Braces mode depth src body tail) (open_ : depth ≠ 0) :
    ∃ inside, body = inside ++ ['}'] := by
  induction h with
  | done => contradiction
  | @span c cs piece rest d body tail best live more ih =>
    by_cases closed : body = []
    · have depth := more.empty.mp closed
      unfold afterDepth at depth
      split at depth
      · split at depth
        · omega
        · split at depth
          · rename_i hit; exact ⟨[],by simp [closed,hit]⟩
          · omega
      · omega
    obtain ⟨a,rfl⟩ := ih (mt more.empty.mpr closed)
    exact ⟨piece ++ a,by simp⟩

def endpoint (pos : Nat) (site : Site) (chars : List Char) : Point := ⟨pos + width chars,advance site chars⟩

private theorem endpoint_append (pos : Nat) (site : Site) (a b : List Char) :
    endpoint pos site (a ++ b) = endpoint (pos + width a) (advance site a) b := by
  simp [endpoint,Nat.add_assoc]

theorem close_iff (h : Suffix text pos src) : close text path mode pos line col depth = .ok (some target) ↔
    ∃ body tail, Braces mode depth src body tail ∧ endpoint pos (.atPosition line col) body = target := by
  cases depth with
  | zero =>
    rw [close,if_pos (beq_self_eq_true 0)]
    constructor
    · intro h; cases h; exact ⟨_,_,.done,rfl⟩
    · rintro ⟨_,_,brace,rfl⟩; cases brace; rfl
  | succ d =>
    rw [close,if_neg (by simp)]
    cases src with
    | nil =>
      rw [dif_neg (by rw [h.empty]; exact Nat.lt_irrefl _)]
      constructor
      · intro bad; cases bad
      · rintro ⟨_,_,brace,_⟩; cases brace
    | cons c cs =>
      rw [dif_pos h.inside]
      let site := Site.atPosition line col
      let k : Grammar.Lexer.Continue (Option Point) := fun i l column spelling =>
        close text path mode i l column (nest (d+1) spelling)
      change Vive.Surface.Lexer.scanStep text path mode pos line col h.inside (fun i => k i.val) = _ ↔ _
      rcases Grammar.Lexer.scanStep_effect (path := path) (mode := mode) (line := line) (col := col) h k with
        ⟨miss,fail⟩ | ⟨piece,rest,best,live,eq⟩
      · rw [fail]
        constructor
        · intro bad; cases bad
        · rintro ⟨_,_,brace,_⟩; cases brace with | span chosen => exact (chosen.exists miss).elim
      · rw [eq,Grammar.Lexer.resumed]
        simp only [k,nest_eq]
        rw [close_iff (Suffix.advance (best.split ▸ h)),Grammar.Lexer.advance_origin]
        constructor
        · rintro ⟨body,tail,b,e⟩
          exact ⟨_,_,.span best live b,by rw [endpoint_append,e]⟩
        · rintro ⟨_,_,braces,e⟩
          cases braces with
          | span chosen _ later =>
            obtain ⟨rfl,rfl⟩ := best.unique chosen
            rw [endpoint_append] at e
            exact ⟨_,_,later,e⟩
termination_by src.length
decreasing_by
  have split_ := congrArg List.length best.split
  have full : 0 < piece.length := List.length_pos_iff.mpr live
  simp only [List.length_append] at split_
  subst_vars
  omega

end ViveProofs.CoreSyntax.Embedded
