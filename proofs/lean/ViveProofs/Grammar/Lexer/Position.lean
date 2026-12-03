-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Matching

/-! Source columns count Unicode scalars. A line feed advances the line
    and restarts at column one. Byte offsets advance by the UTF-8 width. -/
namespace ViveProofs.Grammar.Lexer
open ViveProofs.Text
open Vive.Surface (Site)

def tick (site : Site) (c : Char) : Site :=
  if c = '\n' then .atPosition (site.line+1) 1 else .atPosition site.line (site.column+1)

def advance (site : Site) (text : List Char) : Site := text.foldl tick site

@[simp] theorem advance_nil : advance site [] = site := rfl

@[simp] theorem advance_cons : advance site (c :: cs) = advance (tick site c) cs := rfl

@[simp] theorem advance_append : advance site (xs ++ ys) = advance (advance site xs) ys :=
  List.foldl_append

theorem advance_origin (line col : Nat) (cs : List Char) :
    let end_ := advance (.atPosition line col) cs
    Site.atPosition end_.line end_.column = end_ := by
  induction cs generalizing line col with
  | nil => rfl
  | cons c cs ih =>
    rw [advance_cons, tick]
    split <;> exact ih _ _

def SingleLine := Run (· ≠ '\n')

theorem advance_line (site : Site) (xs : List Char) :
    (advance site xs).line = site.line + xs.count '\n' := by
  induction xs generalizing site with
  | nil => simp
  | cons c cs ih =>
    rw [advance_cons, ih, List.count_cons]
    by_cases e : c = '\n' <;> simp [tick, Site.atPosition, e] <;> omega

theorem advance_same (line col : Nat) (same : SingleLine xs) :
    advance (.atPosition line col) xs = .atPosition line (col + xs.length) := by
  induction xs generalizing col with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨no, rest⟩ := List.forall_mem_cons.mp same
    have moved : tick (.atPosition line col) c = .atPosition line (col+1) := if_neg no
    rw [advance_cons, moved, ih _ rest, List.length_cons]
    congr 1
    omega

theorem advance_plain (line col : Nat) (plain : Run Plain xs) :
    advance (.atPosition line col) xs = .atPosition line (col + width xs) := by
  rw [advance_same _ _ (fun c in_ => (plain c in_).2), Run.ascii_width (fun c in_ => (plain c in_).1)]

def linePosition (line : Nat) (p : Vive.Surface.Lexer.Offset start × Nat) : Nat × Site :=
  (p.1.val, .atPosition line p.2)

/-- The bytes and source coordinates agree with the same maximal prefix. -/
def Consumed (form : Spelling) (src : List Char) (pos : Nat) (site : Site) (endAt : Nat × Site) :=
  ∃ token rest, Longest form src token rest ∧ endAt = (pos + width token, advance site token)

theorem Consumed.prepend (h : Consumed form src (pos + c.utf8Size) (tick site c) out)
    (step : ∀ w r, src = w ++ r → (next (c :: w) ↔ form w)) :
    Consumed next (c :: src) pos site out := by
  obtain ⟨w, r, best, rfl⟩ := h
  refine ⟨c :: w, r, best.prepend ((step _ _ best.split).mpr best.valid) (fun w r eq => (step w r eq).mp), ?_⟩
  simp [Nat.add_assoc]

/-- A delimited span either reaches its last character or has no legal
    ending in the supplied input. -/
def Delimited (form : Spelling) (src : List Char) (pos : Nat) (site : Site) : Option (Nat × Site) → Prop
  | none => Missing form src
  | some out => Consumed form src pos site out

theorem Delimited.prepend (h : Delimited form src (pos + c.utf8Size) (tick site c) out)
    (nil : ¬next []) (step : ∀ w r, src = w ++ r → (next (c :: w) ↔ form w)) :
    Delimited next (c :: src) pos site out := by
  cases out with
  | none => exact Missing.prepend h nil (fun w r eq => (step w r eq).mp)
  | some _ => exact Consumed.prepend h step

end ViveProofs.Grammar.Lexer
