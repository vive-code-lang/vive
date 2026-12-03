-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Order.Chain
import ViveProofs.Scheduling.Admission.Events

namespace ViveProofs.Scheduling.Admission.Order
open Vive.Core Reference

open Vive.Compiler.Correspondence.Tasks.History (Stamp)
variable {plan : Plan p}

def denialKey : List Vote → Option String
  | [] => none
  | (q,false)::_ => some q.decl.name
  | (_,true)::tail => denialKey tail

theorem Chain.location (chain : Chain plan n vs) (no : denialKey vs = some name) :
    name ∈ owners p ∧ plan.rank name 0 ≤ n := by
  induction chain with
  | empty => cases no
  | declined ok => cases no; exact ⟨ok.1,Nat.le_of_eq ok.2.2.2⟩
  | issued ok _ ih =>
    obtain ⟨mem,limit⟩ := ih no
    have upper := ok.2.2.2
    exact ⟨mem,by omega⟩

/-- The single optional denial explains every recorded decision. -/
theorem Chain.matchesKey (chain : Chain plan n vs) (mem : (q,b) ∈ vs) (pc := 0) :
    (!Mask.rejects (denialKey vs).toList q pc) = b := by
  induction chain with
  | empty => simp at mem
  | declined ok =>
    cases List.mem_singleton.mp mem
    simp [denialKey,Mask.rejects_all,ok.2.1]
  | @issued n proc tail valid_ _ ih =>
    rcases List.mem_cons.mp mem with same | more
    · cases same
      have diff : denialKey tail ≠ some q.decl.name := by
        intro eq
        have small := (Chain.location (by assumption) eq).2
        change height plan q ≤ height plan q - 1 at small
        have pos := valid_.2.2.1
        omega
      cases flag : denialKey tail
      · simp [denialKey,flag,Mask.rejects_all]
      · rename_i name
        have ne : name ≠ q.decl.name := fun eq => diff (eq ▸ flag)
        simp [denialKey,flag,Mask.rejects_all,ne,Ne.symm ne]
    · exact ih more

private theorem possible (yes : launch policy a b) : launch policy a true := by
  simp only [launch,Bool.or_eq_true,Bool.and_eq_true] at yes ⊢
  rcases yes with pos | ⟨permit,_⟩
  · exact .inl pos
  · exact .inr ⟨permit,True.intro⟩

theorem admitted {log : List Stamp} (chain : Chain plan n (decisions log))
    (actual : ∀ s ∈ log, Seen policy vote s) :
    Mask.agrees (denialKey (decisions log)).toList policy log := by
  intro s mem
  unfold Mask.compatible
  split
  · rename_i a hit
    intro gate_
    have cast_ : ballot s = some (a.frame.proc,issued s.after) := by simp [ballot,hit,choice,gate_]
    have flag := chain.matchesKey (pc := a.frame.pc) (List.mem_filterMap.mpr ⟨s,mem,cast_⟩)
    rw [flag]
    cases pos : issued s.after
    · rfl
    · obtain ⟨_,choice_⟩ := actual s mem a hit gate_
      have yes := possible (choice_.symm.trans pos)
      simp [yes]
  · trivial

end ViveProofs.Scheduling.Admission.Order
