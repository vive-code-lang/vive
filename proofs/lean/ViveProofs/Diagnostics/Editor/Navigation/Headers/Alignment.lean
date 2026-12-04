-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Headers.Buckets
import ViveProofs.Diagnostics.Editor.Navigation.Headers.After

/-! The cursor after any original lexer token addresses exactly its remaining source stream in the row index. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation.Headers
open Vive.Editor

open Vive.Surface (Token lexFrame)
open Position (Before)

private theorem consumed {ts : List Token} (all_ : ∀ t ∈ ts, Before t kw) : below (ts ++ kw :: more) kw.line = below more kw.line := by
  have none_ : below ts kw.line = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t mem
    have := line_mono (all_ t mem)
    simp;omega
  unfold below at *
  simp [none_]

private theorem remainder {kw : Token} {ts : List Token} (sorted_ : ts.Pairwise Before) (pos : 0 < kw.line) (all_ : ∀ t ∈ ts, Before kw t) :
    onLine ts kw.line ++ below ts kw.line = ts := by
  have eq := group sorted_ (kw.line-1)
  rw [Nat.sub_add_cancel (by omega)] at eq
  rw [←eq]
  apply List.filter_eq_self.mpr
  intro v mem
  have := line_mono (all_ v mem)
  simp;omega

structure Alignment (d : Document) (pre : List Token) (kw : Token) (tail_ : List Token) : Prop where
  bucket : (d.row kw.line).toList = onLine pre kw.line ++ kw :: onLine tail_ kw.line
  future : rest d (kw.line-1) ((onLine pre kw.line).length+1) = tail_
  lower : ∀ t ∈ onLine pre kw.line, t.column < kw.column

theorem aligned {kw : Token} (lexed : lexFrame path text 1 = .ok ts) (split_ : real ts.toList = pre ++ kw :: xs) :
    Alignment (Document.parse path text) pre kw xs := by
  have mem : kw ∈ real ts.toList := by simp [split_]
  obtain ⟨pos,bound⟩ := row_range lexed mem
  have sorted_ := sorted lexed
  rw [split_] at sorted_
  obtain ⟨_,tail_,prior⟩ := List.pairwise_append.mp sorted_
  have before_ t (hit : t ∈ pre) := prior t hit kw List.mem_cons_self
  have head := bucket lexed pos bound
  rw [split_] at head
  have row : ((Document.parse path text).row kw.line).toList = onLine pre kw.line ++ kw :: onLine xs kw.line := by
    simpa [onLine] using head
  refine ⟨row,?_,?_⟩
  · unfold rest
    rw [Nat.sub_add_cancel (by omega),row,ordered_rows lexed,split_,consumed before_]
    simpa [List.drop_append] using remainder tail_.tail pos (List.pairwise_cons.mp tail_).1
  · intro t h
    obtain ⟨member,line_⟩ := List.mem_filter.mp h
    have same := eq_of_beq line_
    have placement := before_ _ member
    change t.line < kw.line ∨ t.line = kw.line ∧ t.column + t.text.length ≤ kw.column at placement
    obtain ⟨s⟩ := real_token lexed (split_.symm ▸ List.mem_append_left _ member)
    have := s.nonempty
    omega

end Navigation.Headers

end ViveProofs.Diagnostics.Editor
