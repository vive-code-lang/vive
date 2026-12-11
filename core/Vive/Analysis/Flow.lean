-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow.Graph
import Vive.Analysis.Flow.Solver

namespace Vive.Analysis
open Flow (allIndices)

private theorem allIndices_eq (p : Nat → Bool) (n : Nat) :
    allIndices p n = (List.range n).all p := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allIndices, List.range_succ, ih, Bool.and_comm]

theorem forward_closed [BEq α] {a : Array (Option α)}
    (produced : forward size entry join transfer = some a) :
    closed entry join transfer a = true := by
  unfold forward at produced
  cases h : (iterate size entry (fun _ _ => join) transfer).2 <;> simp [h] at produced
  exact produced.2 ▸ produced.1

/-- Local justifications for the entry, transfer, and join are sufficient to
    establish all facts used by codegen, including unreachability of a block
    marked `none`. No assumption on scheduler order or loop trip count. -/
theorem closedBy_facts_at_visit {meaning : Nat → α → σ → Prop}
    (accepted : closedBy covers entry transfer a = true)
    (initialOK : meaning 0 entry initial)
    (joinOK : ∀ {pc old out x}, covers old out = true → meaning pc out x → meaning pc old x)
    (edgeOK : ∀ {pc f x dst y}, meaning pc f x → step pc x dst y →
      ∃ out, (dst, out) ∈ transfer pc f ∧ meaning dst out y)
    (visit : Visit step initial pc x) :
    ∃ f, factAt a pc = some f ∧ meaning pc f x := by
  have valid := Bool.and_eq_true_iff.mp accepted
  have obtainFact : ∀ {pc out x}, (factAt a pc).any (covers · out) = true →
      meaning pc out x → ∃ f, factAt a pc = some f ∧ meaning pc f x := by
    intro pc out x stored correct
    cases h : factAt a pc with
    | none => simp [h] at stored
    | some f => exact ⟨f,rfl,joinOK (by simpa [h] using stored) correct⟩
  induction visit with
  | entry => exact obtainFact valid.1 initialOK
  | @next pc x dst y _ taken ih =>
    obtain ⟨f, atPC, fit⟩ := ih
    obtain ⟨out, outgoing, fit'⟩ := edgeOK fit taken
    have bounded : pc < a.size := by
      by_cases h : pc < a.size
      · exact h
      · simp [factAt, getElem?_neg a pc h] at atPC
    have block := List.all_eq_true.mp ((allIndices_eq ..) ▸ valid.2) pc (List.mem_range.mpr bounded)
    rw [atPC] at block
    exact obtainFact (List.all_eq_true.mp block _ outgoing) fit'

theorem closed_facts_at_visit [BEq α] [LawfulBEq α] {meaning : Nat → α → σ → Prop}
    (accepted : closed entry join transfer a = true)
    (initialOK : meaning 0 entry initial)
    (joinOK : ∀ {pc old out x}, join old out == old → meaning pc out x → meaning pc old x)
    (edgeOK : ∀ {pc f x dst y}, meaning pc f x → step pc x dst y →
      ∃ out, (dst, out) ∈ transfer pc f ∧ meaning dst out y)
    (visit : Visit step initial pc x) :
    ∃ f, factAt a pc = some f ∧ meaning pc f x := by
  apply closedBy_facts_at_visit (accepted := accepted) initialOK _ edgeOK visit
  intro pc old out x covered correct
  rcases Bool.or_eq_true_iff.mp covered with same | joined
  · exact beq_iff_eq.mp same ▸ correct
  · exact joinOK joined correct

theorem closed_facts_on_visit [BEq α] [LawfulBEq α] {meaning : α → σ → Prop}
    (accepted : closed entry join transfer a = true)
    (initialOK : meaning entry initial)
    (joinOK : ∀ {old out x}, join old out == old → meaning out x → meaning old x)
    (edgeOK : ∀ {pc f x dst y}, meaning f x → step pc x dst y →
      ∃ out, (dst, out) ∈ transfer pc f ∧ meaning out y)
    (visit : Visit step initial pc x) :
    ∃ f, factAt a pc = some f ∧ meaning f x :=
  closed_facts_at_visit (meaning := fun _ => meaning) accepted initialOK joinOK edgeOK visit

theorem facts_on_visit [BEq α] [LawfulBEq α] {meaning : α → σ → Prop}
    (accepted : forward size entry join transfer = some a)
    (initialOK : meaning entry initial)
    (joinOK : ∀ {old out x}, join old out == old → meaning out x → meaning old x)
    (edgeOK : ∀ {pc f x dst y}, meaning f x → step pc x dst y →
      ∃ out, (dst, out) ∈ transfer pc f ∧ meaning out y)
    (visit : Visit step initial pc x) :
    ∃ f, factAt a pc = some f ∧ meaning f x :=
  closed_facts_on_visit (forward_closed accepted) initialOK joinOK edgeOK visit

@[simp] theorem FlowGraph.mem_coalesce [DecidableEq ε] {item : Nat × ε} :
    item ∈ FlowGraph.coalesce edges ↔ item ∈ edges := by
  unfold FlowGraph.coalesce
  split
  · split <;> simp_all
  · rfl

/-- For a labeled graph it suffices to justify the update on each event. -/
theorem FlowGraph.onVisit [BEq α] [LawfulBEq α] {g : FlowGraph ε} {meaning : α → σ → Prop}
    (solved : forward size entry join (g.transfer update) = some table)
    (initialOK : meaning entry initial)
    (joined : ∀ {old out x}, meaning out x → meaning (join old out) x)
    (edge : ∀ {dst e old x y}, meaning old x → permits e x y → meaning (update dst e old) y)
    (visit : Visit (g.Step permits) initial pc x) :
    ∃ f, (table[pc]?).join = some f ∧ meaning f x :=
  facts_on_visit solved initialOK (fun eq valid => beq_iff_eq.mp eq ▸ joined valid)
    (fun valid ⟨e,member,taken⟩ => ⟨_,List.mem_map.mpr ⟨(_,e),member,rfl⟩,edge valid taken⟩) visit

end Vive.Analysis
