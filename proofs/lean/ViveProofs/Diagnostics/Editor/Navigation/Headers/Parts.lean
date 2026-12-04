-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.After
import ViveProofs.Parser.Operands.Rendering

/-! The selected token span is a prefix of the actual lexical stream whose contents render to the frame word. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token)
open Vive.Surface.Frame (symbolText)
open Parser.Operands (render spelling render_eq symbol_eq)

theorem render_cons (t : Token) (ts : List Token) : render (t::ts) = symbolText t ++ render ts := by
  apply String.ext
  change (render (t::ts)).toList = (symbolText t).toList ++ (render ts).toList
  rw [render_eq,render_eq,symbol_eq,List.flatMap_cons]

theorem Word.parts (h : Word stream ident site) :
    ∃ pre tail, stream = pre ++ tail ∧ pre.head? = some site.1 ∧ pre.getLast? = some site.2 ∧ render pre = ident := by
  induction h with
  | end_ t => exact ⟨[t],_,rfl,rfl,rfl,by rw [render_cons,show render [] = "" from rfl,String.append_empty]⟩
  | more t _ _ ih =>
    obtain ⟨ps,rest_,eq,first_,last_,term⟩ := ih
    refine ⟨t::ps,rest_,by simp [eq],rfl,?_,by rw [render_cons,term]⟩
    cases ps
    · cases first_
    · exact last_

theorem render_one (t : Token) : render [t] = symbolText t := by
  rw [render_cons,show render [] = "" from rfl,String.append_empty]

private theorem nonempty {ps : List Token} (last_ : ps.getLast? = some t) (has : symbolText t ≠ "") : 0 < (render ps).length := by
  induction ps with
  | nil => cases last_
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases Option.some.inj last_
      rw [render_one]
      have pos (s : String) (h : s ≠ "") : 0 < s.length := by
        obtain ⟨cs⟩ := s
        cases cs
        · exact (h rfl).elim
        · exact Nat.zero_lt_succ _
      exact pos _ has
    | cons y ys =>
      have tail := ih last_
      rw [render_cons,String.length_append]
      omega

theorem of_parts (ps : List Token) (start : ps.head? = some t) (stop : ps.getLast? = some u) (last_ : symbolText u ≠ "") :
    Word (ps ++ later) (render ps) (t,u) := by
  induction ps generalizing t with
  | nil => cases start
  | cons x xs ih =>
    cases Option.some.inj start
    cases xs with
    | nil => cases Option.some.inj stop;rw [render_one];exact .end_ _
    | cons y ys =>
      rw [render_cons]
      have len := nonempty (ps := y::ys) stop last_
      apply Word.more _ _ (ih rfl stop)
      intro eq
      have same := congrArg String.length eq
      rw [String.length_append] at same
      omega

theorem possible (ps : List Token) (full : ps ≠ []) : ∃ site, Word (ps ++ later) (render ps) site := by
  induction ps with
  | nil => contradiction
  | cons t ps ih =>
    rw [render_cons]
    by_cases done_ : symbolText t ++ render ps = symbolText t
    · rw [done_];exact ⟨_,.end_ _⟩
    have next : ps ≠ [] := by
      intro no
      rw [no,show render [] = "" from rfl,String.append_empty] at done_
      exact done_ rfl
    obtain ⟨⟨_,_⟩,tail⟩ := ih next
    exact ⟨_,.more _ done_ tail⟩

/-- For any nonempty candidate prefix with a final nonempty part,
    the editor selects the full range of the parser's rendered word. -/
theorem matched (head : Start d line col idx) (seen : rest d (line-1) (idx+1) = ps ++ tail)
    (start : ps.head? = some t) (stop : ps.getLast? = some u) (last_ : symbolText u ≠ "") :
    d.findProcedure (render ps) line col = some (t,u) :=
  selected ⟨idx,head,seen.symm ▸ of_parts ps start stop last_⟩

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
