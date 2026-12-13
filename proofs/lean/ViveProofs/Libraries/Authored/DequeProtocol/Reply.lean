-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeProtocol.Probe

/-! A partition reply can only select the two extreme order codes.
    An invalid comparison leaves the pending role available for retry. -/
namespace ViveProofs.Libraries.Authored.DequeProtocol
open Vive.Core Reference Library Collection

namespace Reply
variable (r : Reply)
local notation "e" => r.toSearch.env r.word

private def target (n : Nat) :=
  if r.scan.back=0 then
    if r.scan.remaining=0 then Plan.inRun (if n=0 then Plan.base+1 else Plan.base) (if n=1 then 1 else 0)
    else Plan.inRun (if n<2 then Plan.mid else Plan.base) 0
  else if n=1 then Plan.equal else if n=0 then Plan.second else Plan.first

private theorem chosen (part : Bool) : (Plan.reply part).answer e =
    if r.order part ≤ 2 then ⟨true,[Plan.root,none,bits Plan.order,r.target (r.order part)],[]⟩
    else ⟨false,Plan.given,[]⟩ := by
  have two : index e 2 = 2 := rfl
  cases part <;>
    simp only [Plan.reply,Plan.send,success,refuse,Contract.answer,Adapter.Diagram.eval,
      Laws.eq,Laws.lt,Laws.le,Laws.atZero,Laws.atOne,two,Search.order,Search.back,Search.remaining,
      decide_eq_true_eq,order,Bool.false_eq_true,↓reduceIte]
  · by_cases ok : r.word.toNat ≤ 2
    · have codes : r.word.toNat=0 ∨ r.word.toNat=1 ∨ r.word.toNat=2 := by omega
      rcases codes with h|h|h <;> by_cases b : r.scan.back=0 <;> by_cases last : r.scan.remaining=0 <;>
        simp [h,b,last,target]
    · simp [ok]
  · by_cases before : r.word.toNat=0 <;> by_cases b : r.scan.back=0 <;> by_cases last : r.scan.remaining=0 <;>
      simp [before,b,last,target]

private theorem resumed (h : n ≤ 2) : value e (r.target n) = (r.scan.next n).token := by
  have inc : index e (Plan.base+1) = r.scan.base+1 := by
    have := r.sound.physical
    have := r.valid.limit
    rw [Laws.add _ (by rw [Search.base,Laws.atOne];omega),Search.base,Laws.atOne]
  have codes : n=0 ∨ n=1 ∨ n=2 := by omega
  by_cases b : r.scan.back=0
  · rcases codes with rfl|rfl|rfl <;> by_cases last : r.scan.remaining=0 <;>
      simp [target,Scan.next,Scan.token,Scan.trim,Scan.skip,Scan.middle,Plan.inRun,evalRole,inc,b,last,flag]
  · rcases codes with rfl|rfl|rfl <;>
      simp [target,Scan.next,Scan.token,Scan.trim,Scan.remaining,Plan.equal,Plan.second,Plan.first,evalRole,b,flag]

theorem answered (part : Bool) : (Plan.reply part).spec e = respond part r := by
  have word : value e (bits Plan.order)=Value.word r.word := rfl
  rw [Contract.spec,chosen]
  by_cases h : r.order part ≤ 2
  · simp only [if_pos h,Plan.reply,Plan.given,interpret,List.map_cons,Option.map,Search.view,Search.pending,word,
      resumed r h,respond];rfl
  · simp only [if_neg h,Plan.reply,Plan.given,interpret,List.map_cons,Option.map,Search.view,Search.pending,word,respond];rfl

end Reply
def respond? (part : Bool) := Delegate.lift (Reply.respond part) (fun r => r.toSearch.env r.word)
  (fun r => r.answered part)

end ViveProofs.Libraries.Authored.DequeProtocol
