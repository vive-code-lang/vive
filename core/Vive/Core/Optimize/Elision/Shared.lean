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

inductive Shared.Flag (c : Shared p r) (exec : Stream.Relation) (start : Slots) : Nat → Slots → Bool → Prop
  | first (gate : active = true → r.header = 0 ∧ c.test start) : c.Flag exec start 0 start active
  | next (prior : c.Flag exec start pc s old) (edge : exec pc s dst t)
      (flag : if !(members r).contains pc && dst == r.header then active = true → c.test t else active = old) :
      c.Flag exec start dst t active

theorem Shared.Flag.map {c : Shared p r} (path : c.Flag exec start pc s active)
    (transport : ∀ {i a j b}, exec i a j b → other i a j b) : c.Flag other start pc s active := by
  induction path with
  | first gate => exact .first gate
  | next _ edge flag prev => exact .next prev (transport edge) flag

abbrev Shared.Visit (c : Shared p r) (policy : RunPolicy) :=
  c.Flag (Stream.Step (Stream.frame c.requires) p policy)

theorem Shared.Visit.first_guard {c : Shared p r} (trace : Shared.Visit c policy start pc s flag) :
    Analysis.Visit (RawStep p policy) start pc s ∧
    (flag = true → (members r).contains pc → ∃ init lap, init.size = start.size ∧
      Entered p r.header (members r) policy init ∧ c.test init ∧
      Stream.Path (Stream.frame c.requires) p policy (members r) r.header init lap pc s) := by
  induction trace with
  | first gate =>
    refine ⟨.entry,fun active _ => ?_⟩
    obtain ⟨atZero,passed⟩ := gate active
    exact ⟨_,0,rfl,.first atZero,passed,by rw [atZero]; exact .enter⟩
  | @next pc s old dst t flag _ edge update ih =>
    have steps := ih.1.next edge.raw
    refine ⟨steps,fun active here => ?_⟩
    cases before : (members r).contains pc
    · have target := Stream.external c.single edge.raw before here
      subst dst
      simp only [before,Bool.not_false,beq_self_eq_true,Bool.and_true,if_true] at update
      exact ⟨_,0,RawStep.size steps,.next ih.1 edge.raw before,update active,.enter⟩
    · simp only [before,Bool.not_true,Bool.false_and,Bool.false_eq_true,if_false] at update
      obtain ⟨init,j,size,entered,passed,path⟩ := ih.2 (update.symm.trans active) before
      exact ⟨_,_,size,entered,passed,path.edge before here edge⟩

theorem Shared.safe (c : Shared p r) (field : span ∈ c.spans.toList)
    (shape : p.decl.slots.length ≤ start.size) (path : c.Visit policy start span.pc s true)
    (actual : p.code[span.pc]?.bind Access.atInstr = some a) (index : readArg s a.index = .ok i) :
    i.toNat + a.width ≤ extent s a.owner := by
  obtain ⟨init,j,size,entered,gate,steps⟩ := (Shared.Visit.first_guard path).2 rfl (List.all_eq_true.mp c.covered _ field)
  obtain ⟨_,_,_,control,stop,count,guards,fit,bases⟩ := gate
  obtain ⟨_,base⟩ := bases _ field
  exact (c.toApproved.access field (Access.inStream p actual) (by rwa [size]) entered guards control stop base count fit steps index).2.2

end Vive.Core.Loops.Ordered
