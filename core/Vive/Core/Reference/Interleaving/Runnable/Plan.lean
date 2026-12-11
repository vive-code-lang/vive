-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Activations
import Vive.Core.Reference.Interleaving.Runnable.Banks
import Vive.Core.Reference.Interleaving.Runnable.Prefix

/-! A live worker's frame realizes the operand plan. Together with
    the provider's input contract, this suffices for the selected step. -/
namespace Vive.Core.Reference.Interleaving.Runnable
open Scheduler (Activation World)
open FrameOccupancy.Composition

/-- Every issued foreign request with declared operands can be processed.
    A successful attempt may suspend without a reply. -/
def Accepts (p : Checked) (names : List String) (driver : Hosted.Driver σ) :=
  ∀ q, Hosted.Registered p names q → q.decl.nativeLeaf.isSome →
    ∀ input, FrameOccupancy.Composition.Inputs p.records q.decl input → ∀ mem host, (driver q.decl input mem host).isOk

variable {a : Activation} {w : World} {driver : Hosted.Driver σ} {host : σ}

private theorem instruction (accepts : Accepts p names driver) (typed : Hosted.Site src p names a.frame)
    (seen : Matches p.records input row a.frame.slots) (width : Aligned a)
    (at_ : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (ok : Operands p a.frame.proc a.frame.pc row op) :
    Data p cfg policy a w driver host (.step op y n) := by
  unfold Operands at ok
  split at ok
  · obtain ⟨_,ran⟩ := result ok
    obtain ⟨_,gate,ran⟩ := Result.bind_ok ran
    obtain ⟨_,left,ran⟩ := Result.bind_ok ran
    obtain ⟨_,right,_⟩ := Result.bind_ok ran
    exact .fork gate left right
  · obtain ⟨_,resolved⟩ := result ok.1
    obtain ⟨_,inputs⟩ := seen.prepares ok.2
    refine .call resolved (by rw [inputs]; rfl) ?_
    intro actual parents got foreign
    obtain ⟨callee,valid⟩ := typed.call at_ resolved got
    exact accepts _ callee foreign actual valid _ _
  · apply Data.protocol
    intro _ i eq
    rw [eq] at ok
    change WordOperand row (.reg i) at ok
    obtain ⟨_,word⟩ := seen.word ok
    rw [word]; rfl
  · exact .bank (runsBank seen width ok)
  · exact .choice
  · obtain ⟨_,ran⟩ := seen.runs ok
    exact .primitive (by assumption) ran

private theorem Plan.local_ (ok : Plan src p names) (accepts : Accepts p names driver) (width : Aligned a)
    (typed : Hosted.Site src p names a.frame) (inside : a.frame.pc < a.frame.proc.code.size) :
    ∃ instr, a.frame.proc.code[a.frame.pc]? = some instr ∧ Data p cfg policy a w driver host instr := by
  obtain ⟨name,known,found⟩ := typed.known
  obtain ⟨size,rows,compute,live,input,seen⟩ := typed.typed
  have hit_ := getElem?_pos a.frame.proc.code a.frame.pc inside
  refine ⟨_,hit_,?_⟩
  cases instr : a.frame.proc.code[a.frame.pc] with
  | ret => exact .ret
  | fault => exact .fault
  | jump => exact .jump
  | step =>
    rw [instr] at hit_
    have at_ := ok.operands known found compute (live.size_eq.trans size) hit_
    exact instruction accepts typed seen width hit_ at_

private theorem visited (visits : Hosted.Visits src p names policy q args t) (here : Hosted.focus path t = some a) :
    Hosted.Site src p names a.frame ∧ a.frame.pc < a.frame.proc.code.size := by
  induction visits generalizing path with
  | active frame =>
    cases path <;> simp [Hosted.focus] at here
    cases here
    exact ⟨frame.site,frame.inside⟩
  | done => cases path <;> simp [Hosted.focus] at here
  | joining _ _ _ _ _ _ il ir =>
    cases path with
    | nil => contradiction
    | cons b rest => cases b <;> first | exact il here | exact ir here

theorem Plan.available (ok : Plan src p names) (accepts : Accepts p names driver) (width : Widths t)
    (grants : Grants p cfg t w)
    (visits : ∀ {path a}, Hosted.focus path t = some a → Hosted.Visits src p names policy q args t) :
    Available p cfg policy driver t w host := by
  refine ⟨grants,fun _ _ here => ?_⟩
  obtain ⟨typed,inside⟩ := visited (visits here) here
  exact ok.local_ accepts (width.focus here) typed inside

end Vive.Core.Reference.Interleaving.Runnable
