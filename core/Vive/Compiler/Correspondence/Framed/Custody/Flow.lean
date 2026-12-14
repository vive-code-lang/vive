-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Custody.Carried
import Vive.Compiler.Correspondence.Framed.Consumption

/-! For each issued loan, validate the storage route at every
    reachable consuming call. A new acquisition starts a fresh
    interval. The route can change at each intervening operation. -/
namespace Vive.Compiler.Correspondence.Framed.Custody.Loan
open Core Reference Analysis.Reachable
open Frame.Order (Actual)
variable {l : Loan} {q : CheckedProc} {start : Slots} {pc : Nat}

def flow (l : Loan) (q : CheckedProc) : Consumer (Option Nat) :=
  let width := q.decl.slots.length
  ⟨l.consumer,none,fun op _ prev => (l.action width op prev).val,Option.isSome⟩

abbrev Seen (l : Loan) (g : Checked) (q : CheckedProc) := (l.flow q).Seen g q

/-- Fix an acquisition command, then ask about arbitrary components
    it borrows. All their observations come from the same visit. -/
theorem follows (expected : Op) (size : start.size = q.decl.slots.length) (h : Actual g q policy start pc s log) :
    ∃ sample, ∀ (l : Loan), l.command = expected → ∃ depth, l.Seen g q pc depth ∧
      l.CarriesAt g q policy start sample pc s log depth := by
  induction h with
  | start => exact ⟨⟨0,start,[]⟩,fun _ _ => ⟨none,Consumer.Seen.initial,by simp [CarriesAt]⟩⟩
  | jump prior hit ih =>
    obtain ⟨at_,get⟩ := ih
    refine ⟨at_,fun l eq => ?_⟩
    obtain ⟨d,seen,live⟩ := get l eq
    exact ⟨d,Consumer.Seen.jump seen hit,fun k e => .jump (live k e) hit⟩
  | @act pc before trace op y n event ok t prior hit act ih =>
    obtain ⟨at_,get⟩ := ih
    refine ⟨sampleAt op expected ⟨pc,before,trace⟩ at_,fun l eq => ?_⟩
    obtain ⟨d,seen,live⟩ := get l eq
    let result := l.action q.decl.slots.length op d
    rw [←eq]
    exact ⟨result.val,Consumer.Seen.act seen hit act,result.property.follows (prior.size.trans size) live prior hit act⟩
  | localTransfer _ no => contradiction

/-- The same slot can supply a different loan on another arm.
    Check every consuming PC aligned with this lexical invocation. -/
abbrev Valid (l : Loan) (p : Frame.Order.Program) (q : CheckedProc) (i : Nat) :=
  ∀ pc depth, l.Seen p.graph q pc depth → Frame.Order.Reached p q i pc →
    (l.flow q).needs q pc = true → depth.isSome = true

def check (l : Loan) (pcs : Frame.Order.Positions p q) (i : Nat) :
    Result (PLift (l.Valid p q i)) := do
  let uses := pcs.lookup i
  let ready ← (l.flow q).checkAt p.graph q (fun pc => uses.contains pc && (l.flow q).needs q pc)
    "the referent may have changed while the argument was borrowed"
  return ⟨fun pc depth seen arrived needed => ready.down pc depth seen (by
    simp [uses,(pcs.reached i pc).mpr arrived,needed])⟩

theorem consumers (expected : Op) (size : start.size = q.decl.slots.length)
    (run : Actual p.graph q policy start pc s log) (call : q.code[pc]? = some (.step (.call name ts args ws) y n))
    (arrived : Frame.Order.Reached p q i pc) :
    ∃ sample, ∀ l : Loan, l.command = expected → l.Valid p q i → l.consumer ∈ args →
      ∃ depth, l.Carries p.graph q policy start sample pc s log depth := by
  obtain ⟨at_,all⟩ := follows expected size run
  refine ⟨at_,fun l same ok used => ?_⟩
  obtain ⟨dep,seen,live⟩ := all l same
  have ready := ok pc dep seen arrived (by simp [Consumer.needs,flow,call,used])
  cases dep with
  | none => contradiction
  | some d => exact ⟨d,live d rfl⟩

end Vive.Compiler.Correspondence.Framed.Custody.Loan
