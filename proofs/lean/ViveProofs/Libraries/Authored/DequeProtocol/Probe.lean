-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeProtocol.Frame

namespace ViveProofs.Libraries.Authored.DequeProtocol
open Vive.Core Reference Library Collection

namespace Search
variable (s : Search)
local notation "e" => s.env 0

private theorem half : index e Plan.half = s.scan.size/2 := by
  change (s.scan.size.toUInt64 >>> 1).toNat = _
  rw [UInt64.toNat_shiftRight,UInt64.toNat_ofNat_of_lt' s.fit.size,Nat.shiftRight_eq_div_pow]; rfl

private def at_ := if s.scan.back=0 then Plan.middle else 0
private def width := if s.scan.back≠0 then Plan.size else if s.scan.size/2=0 then 0 else Plan.size-Plan.half

private theorem midIndex : index e s.at_ = s.scan.middle := by
  unfold at_ Scan.middle
  split
  · have := s.sound.physical
    have := s.valid.fits.1
    rw [Plan.middle,Laws.add _ (by rw [base,half];omega),base,half]
  · rfl

private theorem count : index e s.width = s.scan.remaining := by
  unfold width Scan.remaining
  split
  · exact s.size 0
  · split
    · rfl
    · rw [Laws.sub _ (by rw [half,size];omega),size,half]

private theorem resident (active : s.scan.active) :
    Ring.Plan.src.get e (index e s.at_) = some (s.ring.at_ s.scan.logical) := by
  obtain ⟨low,eq⟩ := Scan.Valid.probe s.scan s.valid s.sound active
  rw [midIndex,←eq]; exact s.valid.live _ low

private theorem selected (active : s.scan.active) :
    Plan.probe.answer e = ⟨true,[Plan.root,none,Plan.pending s.at_ s.width,Sequence.loan Ring.Plan.src s.at_],[]⟩ := by
  have yes : Question.test e (.has Ring.Plan.src s.at_) := by rw [Laws.has,resident s active];rfl
  by_cases b : s.scan.back=0
  · have n : s.scan.size≠0 := by unfold Scan.active at active;omega
    simp only [at_,b,↓reduceIte] at yes
    by_cases last : s.scan.size/2=0 <;>
      simp [Plan.probe,Contract.answer,Adapter.Diagram.eval,half,Plan.lend,success,yes,b,n,last,at_,width]
  · simp only [at_,b,↓reduceIte] at yes
    simp [Plan.probe,Contract.answer,Adapter.Diagram.eval,Plan.lend,success,yes,b,at_,width]

theorem probed : Plan.probe.spec e = s.probe := by
  by_cases live : s.scan.active
  · have held : value e (Sequence.loan Ring.Plan.src s.at_) = Value.reference (s.ring.at_ s.scan.logical) := by
      rw [Laws.loanValue,resident s live];rfl
    have next : value e (Plan.pending s.at_ s.width) = s.scan.pending := by
      simp [Plan.pending,evalRole,midIndex,count,Scan.pending]
    rw [Contract.spec,selected s live]
    simp only [Plan.probe,Plan.input,interpret,List.map_cons,Option.map,view,token,held,next,probe,if_pos live];rfl
  · have zero : s.scan.back=0 ∧ s.scan.size=0 := by unfold Scan.active at live;omega
    have stopped : Plan.probe.answer e = ⟨false,Plan.input,[]⟩ := by
      simp [Plan.probe,Contract.answer,Adapter.Diagram.eval,zero.1,zero.2,refuse]
    rw [Contract.spec,stopped]
    simp only [Plan.probe,Plan.input,interpret,List.map_cons,Option.map,view,token,probe,if_neg live];rfl

theorem finished : Plan.result.spec e = s.result := by
  have pos : value e (bits (Plan.base-Plan.start+Plan.offset)) = Ring.val s.scan.pos := by
    change Value.word (s.scan.base.toUInt64-s.scan.start.toUInt64+s.scan.offset.toUInt64)=_
    rw [word_sub s.sound.start]; simp [Ring.val,Scan.pos]
  have bit : value e (bits Plan.hit) = Ring.val (flag s.scan.found) := rfl
  simp only [Plan.result,Contract.spec,Contract.answer,Adapter.Diagram.eval,Laws.eq,Laws.atZero,
    size,back,decide_eq_true_eq,result,Scan.active]
  by_cases n : s.scan.size=0 <;> by_cases b : s.scan.back=0 <;>
    simp only [n,b,ne_eq,not_true_eq_false,not_false_eq_true,or_false,or_true,↓reduceIte,success,refuse,
      Adapter.Diagram.eval,Plan.input,interpret,List.map_cons,Option.map,view,token,pos,bit] <;> rfl
end Search

def begin? := Delegate.lift initial Ring.Request.input begin_
def probe? := Delegate.lift Search.probe (fun s => s.env 0) Search.probed
def result? := Delegate.lift Search.result (fun s => s.env 0) Search.finished

end ViveProofs.Libraries.Authored.DequeProtocol
