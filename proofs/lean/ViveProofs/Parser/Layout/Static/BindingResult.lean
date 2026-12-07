-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Static.Binding
import ViveProofs.Parser.Total
import ViveProofs.Parser.Total.Result

/-! The captured expression excludes the end marker. Each subexpression
    therefore supplies a terminated input to the ordinary value reader. -/
namespace ViveProofs.Parser.Layout.Static
open Vive.Surface
open Frame.StaticWord (checked eval value binder lineEnd)
open Total (Result After)
open scoped Total

private theorem checkResult (path site n) : Result path (checked path site n) := by
  unfold checked
  split
  · trivial
  · exact Result.syntaxError _ _

private theorem evalResult (path e) : Result path (eval path e) := by
  induction e using Frame.StaticWord.eval.induct with
  | case1 => simp only [eval,checkResult]
  | case2 => rw [eval]; trivial
  | case3 _ _ arg =>
    rw [eval]
    apply arg.bind
    intro n _
    dsimp only
    split
    · trivial
    split <;> first | exact checkResult .. | exact Result.syntaxError _ _
  | case4 _ _ _ left right =>
    rw [eval]
    apply left.bind
    intro x _
    dsimp only
    split
    · trivial
    simp only [pure_bind]
    split
    · trivial
    apply right.bind
    intro y _
    dsimp only
    split <;> first | exact checkResult .. | exact Result.syntaxError _ _
  | case5 e a b c d _ hit =>
    rw [Frame.StaticWord.eval.eq_5 _ _ a b c d,hit]
    exact checkResult ..
  | case6 e a b c d hit =>
    rw [Frame.StaticWord.eval.eq_5 _ _ a b c d,hit]
    exact Result.syntaxError _ _

private def Plain (ts : Array Token) := ∀ i, (h : i < ts.size) → ts[i].text ≠ "<eof>"

private theorem Plain.part (h : Plain ts) (a b) : Plain (ts.extract a b) := by
  intro i live
  rw [Array.getElem_extract]
  apply h

private theorem Line.plain (h : Line ts n start stop) : Plain (ts.extract start stop) := by
  intro i live
  rw [Array.getElem_extract]
  simp only [Array.size_extract] at live
  obtain ⟨_,_,valid⟩ := h.2.2 (start+i) (by omega) (by omega)
  exact valid

private theorem Plain.terminal (h : Plain ts) (site : Site) : Terminal (ts.push (site.token "<eof>")) := by
  refine ⟨by simp [Site.token],?_⟩
  intro t i hit
  rw [Array.getElem?_push] at hit
  split at hit
  · cases hit; simp_all [Site.token]
  · obtain ⟨live,rfl⟩ := Array.getElem?_eq_some_iff.mp hit
    simp [h i live]; omega

private theorem termResult (h : Plain ts) (site : Site) :
    Result path (Pass.finish (expression <* expect "<eof>") (input path ts site)) := by
  let s := input path ts site
  have source : Total.Input s := ⟨h.terminal _,by simp [Named,Total.marker_invalid,s,input,Cursor.hasPlace]⟩
  have term := source.readers.value 1 (by decide)
  have read : After s (expression <* expect "<eof>") := by
    change After s (expression >>= fun e => expect "<eof>" >>= fun _ => pure e)
    resolve After.expect
  exact Result.finish read.start

private theorem valueResult (h : Plain ts) (site active) : Result path (value path ts site active) := by
  rw [value]
  split
  · split
    next y _ =>
      split
      next n _ =>
        split
        next ok =>
          apply (valueResult (h.part _ _) _ _).bind
          intro test _
          apply (valueResult (h.part _ _) _ _).bind
          intro yes _
          apply (valueResult (h.part _ _) _ _).bind
          intros; trivial
        next => exact Result.syntaxError _ _
      next => exact Result.syntaxError _ _
    next => exact Result.syntaxError _ _
  · apply (termResult h site).bind
    rintro ⟨e,_⟩ _
    cases active
    · trivial
    · exact evalResult ..
termination_by ts.size
decreasing_by all_goals simp only [Array.size_extract]; omega

theorem atLineResult (path ts site start) : Result path (Frame.StaticWord.atLine path ts site start) := by
  unfold Frame.StaticWord.atLine
  exact (valueResult (lineEnd_iff.mp rfl).plain _ _).bind (by intros; trivial)

theorem bindingResult (path ts i) : Result path (Frame.StaticWord.read path ts i) := by
  let s : Cursor := {path,tokens:=ts,pos:=i+2}
  have head : After s binder := by
    change After s (Frame.Family.parameter true >>= fun key => expect "=" >>= fun _ => pure key)
    unfold Frame.Family.parameter
    resolve After.expect
  unfold Frame.StaticWord.read
  apply (Result.finish head.start).bind
  rintro ⟨key,t⟩ _
  exact (atLineResult ..).bind (by rintro ⟨_,_⟩ _; trivial)

end ViveProofs.Parser.Layout.Static
