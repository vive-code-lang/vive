-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Paths

/-! Splitting a selected path can never introduce an end marker. A
    multi-character part ends in a name character or colon. The lexer
    marker ends in a closing angle bracket. -/
namespace ViveProofs.Parser.Layout.Template.Selector
open Vive.Surface
open Frame.Selector (inName joined words)

private theorem singleton (b : Char) : [b] ≠ "<eof>".toList := by
  intro eq
  have size := congrArg List.length eq
  simp at size

private theorem extended (next : joined numeric b a) : (a :: r).reverse ≠ "<eof>".toList := by
  intro eq
  have h := congrArg List.getLast? eq
  have last : a = '>' := by simpa using h
  have other : inName '>' = false := by decide
  simp [joined,last,other] at next

private theorem pieces (xs : List Char) (b : Char) (buf : List Char) (acc : List (List Char))
    (current : (b::buf).reverse ≠ "<eof>".toList) (earlier : "<eof>".toList ∉ acc) :
    "<eof>".toList ∉ List.splitBy.loop (joined numeric) xs b buf acc := by
  induction xs generalizing b buf acc with
  | nil => simpa [List.splitBy.loop] using And.intro earlier (Ne.symm current)
  | cons a xs ih =>
    rw [List.splitBy.loop]
    cases h : joined numeric b a
    · exact ih a [] _ (singleton a) (by simpa only [List.mem_cons,not_or] using And.intro (Ne.symm current) earlier)
    · exact ih _ _ _ (extended h) earlier

theorem words_no_eof (s : String) : "<eof>" ∉ words s := by
  unfold words
  split
  · simp only [List.mem_singleton]
    intro eq
    subst s
    contradiction
  intro mem
  obtain ⟨cs,hit,eq⟩ := List.mem_map.mp mem
  have e := congrArg String.toList eq
  change cs = "<eof>".toList at e
  subst cs
  cases xs : s.toList with
  | nil => rw [xs] at hit; cases hit
  | cons t ts =>
    rw [xs,List.splitBy] at hit
    exact pieces ts t [] [] (singleton t) (by simp) hit

private theorem part (ok : t.text ≠ "<eof>") (mem : u ∈ Frame.selectorParts t) : u.text ≠ "<eof>" := by
  unfold Frame.selectorParts at mem
  dsimp only at mem
  split at mem
  · obtain ⟨i,inside,rfl⟩ := List.mem_mapIdx.mp mem
    intro end_
    have item := List.getElem_mem inside
    dsimp only at end_
    rw [end_] at item
    exact words_no_eof _ item
  · obtain rfl := List.mem_singleton.mp mem
    exact ok

private theorem push_all (xs : List Token) (out : Array Token) :
    (xs.foldl Array.push out).toList = out.toList ++ xs := by
  induction xs generalizing out with
  | nil => simp
  | cons t ts ih => rw [List.foldl_cons, ih]; simp

theorem split_order (ts : Array Token) :
    (Frame.splitOperands ts).toList = ts.toList.flatMap Frame.selectorParts := by
  have step (xs : List Token) (out : Array Token) :
      (xs.foldl (fun acc t => (Frame.selectorParts t).foldl Array.push acc) out).toList =
        out.toList ++ xs.flatMap Frame.selectorParts := by
    induction xs generalizing out with
    | nil => simp
    | cons t ts ih => rw [List.foldl_cons, ih, push_all]; simp
  unfold Frame.splitOperands
  rw [← Array.foldl_toList, step]
  rfl

theorem operands {ts : Array Token} (ok : ∀ t ∈ ts.toList, t.text ≠ "<eof>") :
    ∀ t ∈ (Frame.selectOperands ts).toList, t.text ≠ "<eof>" := by
  unfold Frame.selectOperands
  split
  · rw [split_order]
    intro t hit
    obtain ⟨s,mem,selected⟩ := List.mem_flatMap.mp hit
    exact part (ok _ mem) selected
  · exact ok

end ViveProofs.Parser.Layout.Template.Selector
