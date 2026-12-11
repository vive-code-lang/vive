-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Substitution

/-! The leading token survives arithmetic normalization, named
    substitution, qualification and direct-parameter grouping. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Token)
open Vive.Surface.Frame.Logical (nameIndex)
open Direct (Start Normal)

private theorem first_take {xs : List Token} (found : xs[0]? = some t) (positive : 0 < i) (rest : List Token) :
    (xs.take i ++ rest)[0]? = some t := by
  cases xs <;> cases i <;> simp_all

theorem index_pos (ts : Array Token) : 0 < nameIndex ts := by unfold nameIndex; split <;> decide

theorem Direct.Start.pos (h : Start ts i) : 0 < i := by have := h.forward; omega

theorem Direct.Normal.first (h : Normal ts out) (orig : ts[0]? = some x) : out[0]? = some x := by
  rw [←Array.getElem?_toList] at orig
  cases h with
  | missing => exact orig
  | given begin_ | inserted begin_ => exact first_take orig begin_.pos _

private theorem remove_first (orig : ts[0]? = some x) (pos : 0 < i) :
    (Vive.Surface.Frame.Logical.removeMarker ts i size)[0]? = some x := by
  rw [←Array.getElem?_toList,Direct.removed]
  exact first_take (by simpa using orig) pos _

theorem readPeer_first (h : Vive.Surface.Frame.Logical.readPeer path ts = .ok (input,peer))
    (start : ts[0]? = some x) : input[0]? = some x := by
  open Vive.Surface.Frame.Logical in
  cases found : siblingAt? ts (argumentStart ts) with
  | none =>
    simp [readPeer,found,pure,Except.pure,throw,MonadExceptOf.throw,bind,Except.bind] at h
    rw [←h.1]; exact start
  | some port =>
    obtain ⟨file,stop⟩ := port
    by_cases hidden : ts[0]!.text = "private"
    · simp [readPeer,found,hidden,pure,Except.pure,throw,MonadExceptOf.throw,bind,Except.bind] at h
      rw [←h.1]
      exact remove_first start (by have := Direct.at_least_two ts; omega)
    · simp [readPeer,found,hidden,Vive.Surface.failAt,pure,Except.pure,throw,MonadExceptOf.throw,bind,Except.bind] at h

theorem Direct.Arithmetic.first (h : Direct.Arithmetic ts out) (orig : ts[0]? = some x) : out.1[0]? = some x := by
  obtain ⟨i,at_,raw,progress,mode⟩ := h
  have clean : raw[0]? = some x := by
    rcases progress with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact remove_first orig at_.pos
    · exact orig
  unfold Direct.At at mode
  split at mode
  · rw [mode]; exact clean
  split at mode
  · obtain ⟨_,_,rfl⟩ := mode
    exact remove_first clean at_.pos
  · rw [mode]; exact clean

theorem Replaced.first (h : Replaced table defaults ts i out) (orig : ts[0]? = some x) (pos : 0 < i) : out[0]? = some x := by
  unfold Replaced at h
  split at h
  · obtain ⟨sig,_,_,rfl⟩ := h
    rw [←Array.getElem?_toList]
    unfold Vive.Surface.Frame.Logical.namedPrefix
    split <;> simp only [Array.push_eq_append,Array.toList_append,Array.toList_extract,List.append_assoc,List.drop_zero,Nat.sub_zero]
    · rename_i cold
      have earlier := of_decide_eq_true (Bool.and_eq_true_iff.mp cold).1
      exact first_take (i := i - 1) (by simpa using orig) (by omega) _
    · exact first_take (by simpa using orig) pos _
  · rw [h]; exact orig

theorem Qualified.first (h : Qualified ts i q out) (pos : 0 < i) : out[0]? = ts[0]? := by
  rw [h 0]
  simp [qualifyAt,show i ≠ 0 by omega]

theorem Substituted.first (h : Substituted ts table defaults q out) (orig : ts[0]? = some x) : out[0]? = some x := by
  obtain ⟨raw,read,_,grouped,qual⟩ := h
  rw [qual.first (index_pos ts)]
  obtain ⟨direct,normal,grouped⟩ := grouped
  have first : direct[0]? = some x := by simpa using normal.first (read.first orig (by have := Direct.at_least_two ts; omega))
  unfold Spliced at grouped
  dsimp only at grouped
  split at grouped
  · obtain ⟨_,_,rfl⟩ := grouped
    rw [←Array.getElem?_toList]
    simp only [Array.toList_append,Array.toList_extract,List.drop_zero,Nat.sub_zero]
    exact first_take (by simpa using first) (by omega) _
  · rw [←grouped]; exact first

end ViveProofs.Parser.Headers
