-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.OrderedProof

namespace Vive.Core.Loops.Ordered
open Reference Optimizer Optimizer.Elision

/-- A single shared flag is refreshed on external entry. Branches, including
    the refusal edge, may circulate inside the loop without refreshing it. -/
def Shared.test (c : Shared p r) (s : Slots) : Prop :=
  ∃ x z count, readArg s (.reg c.trip.counter) = .ok x ∧ readArg s c.trip.limit = .ok z ∧
    c.trip.count? x.toNat z.toNat = some count ∧ Stream.Guarded c.guards s ∧
    c.fit.passes s z.toNat count ∧ ∀ f ∈ c.spans.toList, ∃ b, readArg s f.base = .ok b

inductive Shared.Visit (c : Shared p r) (policy : RunPolicy) (start : Slots) : Nat → Slots → Bool → Prop
  | first (gate : active = true → r.header = 0 ∧ c.test start) : c.Visit policy start 0 start active
  | next (prior : c.Visit policy start pc s old) (edge : RawStep p policy pc s dst t)
      (flag : if !(members r).contains pc && dst == r.header then active = true → c.test t else active = old) :
      c.Visit policy start dst t active

private theorem Shared.external (c : Shared p r) (edge : RawStep p policy pc s dst t)
    (outside : (members r).contains pc = false) (inside : (members r).contains dst) : dst = r.header := by
  have all := (Bool.and_eq_true_iff.mp c.single).2
  have lands (ins : Instr) (hit : p.code[pc]? = some ins) :=
    List.all_eq_true.mp all (ins,pc) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hit))
  cases edge with
  | jump site => simpa [outside,inside] using lands _ site
  | windowRefused site | denied site _ =>
    have both := lands _ site
    simp only [outside,Bool.false_or,Bool.and_eq_true] at both
    simpa [inside] using both.2
  | op site _ | scheduled site _ | call site _ _ =>
    have both := lands _ site
    simp only [outside,Bool.false_or,Bool.and_eq_true] at both
    split at inside <;> rename_i outcome
    · simpa [inside,outcome] using both.1
    · simpa [inside,outcome] using both.2

theorem Shared.Visit.first_guard {c : Shared p r} (trace : Shared.Visit c policy start pc s flag) :
    Analysis.Visit (RawStep p policy) start pc s ∧
    (flag = true → (members r).contains pc → ∃ init lap, init.size = start.size ∧
      Entered p r.header (members r) policy init ∧ c.test init ∧
      Stream.Path p policy (members r) r.header init lap pc s) := by
  induction trace with
  | first gate =>
    refine ⟨.entry,fun active _ => ?_⟩
    obtain ⟨atZero,passed⟩ := gate active
    exact ⟨_,0,rfl,.first atZero,passed,by rw [atZero]; exact .enter⟩
  | @next pc s old dst t flag _ edge update ih =>
    have steps := ih.1.next edge
    refine ⟨steps,fun active here => ?_⟩
    cases before : (members r).contains pc
    · have target := c.external edge before here
      subst dst
      simp only [before,Bool.not_false,beq_self_eq_true,Bool.and_true,if_true] at update
      exact ⟨_,0,RawStep.size steps,.next ih.1 edge before,update active,.enter⟩
    · simp only [before,Bool.not_true,Bool.false_and,Bool.false_eq_true,if_false] at update
      obtain ⟨init,j,size,entered,passed,path⟩ := ih.2 (update.symm.trans active) before
      exact ⟨_,_,size,entered,passed,path.edge before here edge⟩

theorem Shared.safe (c : Shared p r) (field : span ∈ c.spans.toList)
    (shape : p.decl.slots.length ≤ start.size) (path : c.Visit policy start span.pc s true)
    (actual : p.code[span.pc]?.bind Access.atInstr = some a) (index : readArg s a.index = .ok i) :
    i.toNat + a.width ≤ extent s a.owner := by
  obtain ⟨init,j,size,entered,gate,steps⟩ := path.first_guard.2 rfl (List.all_eq_true.mp c.covered _ field)
  obtain ⟨_,_,_,control,stop,count,guards,fit,bases⟩ := gate
  obtain ⟨_,base⟩ := bases _ field
  exact (c.toApproved.access field actual (by rwa [size]) entered guards control stop base count fit steps index).2.2

end Vive.Core.Loops.Ordered
