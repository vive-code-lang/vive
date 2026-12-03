-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Control

/-! From any worker visit, recover a common ordered sequence of
    lexical observations for all retained scalar operands in use.
    At an invocation, the source and target prepare the same frame. -/
namespace Vive.Compiler.Correspondence.Frame
open Core Reference Order

namespace ReadUse
variable {initial : Slots}
theorem Valid.point (v : Valid r p size) (member : r ∈ p.script.reads) :
    r.lifetime.point.Valid size (Edge p.graph dec p.read (allowed p.script) policy) := by
  refine Lifetime.Valid.point v ?_
  intro i op permit active
  have safe := of_decide_eq_true (Bool.and_eq_true_iff.mp permit).2
  exact safe _ (List.mem_append_right _ member) active

abbrev Active (p : Order.Program) (i : Nat) (r : ReadUse) := r ∈ p.script.reads ∧ during r i

structure Timeline (p : Order.Program) (dec : Proc) (policy : RunPolicy) (initial : Slots)
    (i : Nat) (slots : Slots) (events : List Event) (seen : Nat → Order.Visit) : Prop where
  read : ∀ r, Active p i r →
    Authored p dec policy initial r.start (seen r.start).slots (seen r.start).events ∧
      (seen r.start).events <+: events ∧ liveAt slots r.saved = liveAt (seen r.start).slots r.place
  ordered : ∀ a b, Active p i a → Active p i b → a.start ≤ b.start →
    (seen a.start).events <+: (seen b.start).events

/-- Every scalar read still in use comes from the same ordered
    sequence of lexical visits, even across assignments and calls. -/
theorem timeline (proof : ∀ r ∈ p.script.reads, r.Valid p initial.size)
    (ran : Authored p dec policy initial i slots events) :
    ∃ seen, Timeline p dec policy initial i slots events seen := by
  obtain ⟨seen,history⟩ := ran.points
  have valid : ∀ r, Active p i r → r.lifetime.point.Valid initial.size (Edge p.graph dec p.read (allowed p.script) policy) :=
    fun r h => (proof r h.1).point h.1
  have live : ∀ r, Active p i r → r.lifetime.point.live i := fun _ h => ⟨Nat.le_of_lt h.2.1,h.2.2⟩
  refine ⟨seen,?_,?_⟩
  · intro r h
    have record := history.at_ _ (valid r h) (live r h)
    unfold Order.Observed at record
    have after : i ≠ r.lifetime.start := Nat.ne_of_gt h.2.1
    simp only [Lifetime.point,if_neg after,↓reduceIte] at record
    exact record
  · intro a b ha hb le
    exact history.ordered _ _ (valid a ha) (valid b hb) (live a ha) (live b hb) le

end ReadUse

/-- Recover all active reads from the same set of ordered visits. -/
theorem Expansion.ordered_operands (t : Expansion commands ctx graph q)
    (size : start.size = q.decl.slots.length) (actual : Actual graph q policy start pc slots events) :
    ∃ i, Reached t.source q i pc ∧ Authored t.source q.decl policy start i slots events ∧
      ∃ seen, ReadUse.Timeline t.source q.decl policy start i slots events seen := by
  obtain ⟨i,at_,history⟩ := t.ordered.prefix size actual
  exact ⟨i,at_,history,ReadUse.timeline (by rw [size]; exact t.held) history⟩

theorem Expansion.call_site (t : Expansion commands ctx graph q)
    (size : start.size = q.decl.slots.length) (actual : Actual graph q policy start pc slots events)
    (at_ : Reached t.source q i pc) (call : q.code[pc]? = some (.step (.call n ts args ws) yes no)) :
    ∃ us y f,
      t.source.read i = some (.step (.call n ts args us) y f) ∧
      us.map (windowRead slots) = ws.map (windowRead slots) ∧
      prepareCall slots args us = prepareCall slots args ws := by
  obtain ⟨_,step,_⟩ := t.ordered _ _ at_
  cases step with
  | action src dst match_ _ =>
    simp only [call,Option.some.injEq,IR.Instruction.step.injEq] at dst
    obtain ⟨rfl,rfl,rfl⟩ := dst
    obtain ⟨us,rfl,coord,prep⟩ := Homes.same_call match_ (Homes.knowledge size actual.visit)
    exact ⟨us,_,_,src,coord,prep⟩
  | rearrange dst ok =>
    simp only [call,Option.some.injEq,IR.Instruction.step.injEq] at dst
    obtain ⟨rfl,_,_⟩ := dst
    simp [allowed,transfer] at ok
  | halt _ dst | fault _ dst | jump _ dst | insertedJump dst => simp [call] at dst

/-- At a concrete call the source command has the selected name,
    type arguments and slot positions. Every window reads the same
    coordinates, and both calls pass or fail the same preflight. -/
theorem Expansion.at_call (t : Expansion commands ctx graph q)
    (size : start.size = q.decl.slots.length) (actual : Actual graph q policy start pc slots events)
    (call : q.code[pc]? = some (.step (.call n ts args ws) yes no)) :
    ∃ i us y f seen, Reached t.source q i pc ∧ Authored t.source q.decl policy start i slots events ∧
      t.source.read i = some (.step (.call n ts args us) y f) ∧
      us.map (windowRead slots) = ws.map (windowRead slots) ∧
      prepareCall slots args us = prepareCall slots args ws ∧
      ReadUse.Timeline t.source q.decl policy start i slots events seen := by
  obtain ⟨i,at_,history,seen,reads⟩ := t.ordered_operands size actual
  obtain ⟨us,y,f,src,coord,prep⟩ := t.call_site size actual at_ call
  exact ⟨i,us,y,f,seen,at_,history,src,coord,prep,reads⟩

variable {start : Slots}

theorem prepared_value_iff {j : Nat} {slots : Slots}
    (arg : args[j]? = some index) (plain : ∀ w ∈ windows, w.position ≠ j)
    (ready : prepareCall slots args windows = .ok (some (actual,parents))) :
    liveAt slots index = .ok v ↔ (entrySlots proc actual)[j]? = some (some v) := by
  have bound : j < actual.size := by rw [prepare_size ready]; exact (List.getElem?_eq_some_iff.mp arg).1
  rw [entrySlots,Array.getElem?_append_left bound,(prepare_plain ready plain).1,
      List.getElem?_toArray,List.getElem?_map,arg]
  change liveAt slots index = .ok v ↔ some slots[index]! = some (some v)
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,liveAt]
  cases slots[index]? with
  | none => simp [Option.join]
  | some x => cases x <;> simp [Option.join]

theorem prepared_value {j : Nat} {slots : Slots}
    (arg : args[j]? = some index) (plain : ∀ w ∈ windows, w.position ≠ j)
    (source : liveAt slots index = .ok v) (ready : prepareCall slots args windows = .ok (some (actual,parents))) :
    (entrySlots proc actual)[j]? = some (some v) := (prepared_value_iff arg plain ready).mp source

/-- A plain actual position receives the operand when the reference
    call prepares its arguments, also when other positions use windows. -/
theorem ReadUse.Timeline.prepared {j : Nat} (t : ReadUse.Timeline p d policy start i slots events seen)
    (read : ReadUse.Active p i r) (arg : args[j]? = some r.saved)
    (plain : ∀ w ∈ windows, w.position ≠ j) (value : liveAt (seen r.start).slots r.place = .ok v)
    (ready : prepareCall slots args windows = .ok (some (actual,parents))) :
    (entrySlots proc actual)[j]? = some (some v) := by
  exact prepared_value arg plain ((t.read r read).2.2.trans value) ready

/-- A completed local call has an actual callee history starting at a
    frame with every tracked, plain scalar input in its formal position. -/
theorem ReadUse.Timeline.worker (t : ReadUse.Timeline p d policy start i slots events seen)
    (reply : Reply p.graph policy (invocation slots n ts args ws) ok out)
    (target : p.graph.findProc? n = some callee) (ordinary : callee.decl.nativeLeaf = none) :
    ∃ actual parents supply pc returned, prepareCall slots args ws = .ok (some (actual,parents)) ∧
      Provider.History p.graph policy supply callee (entrySlots callee actual) pc returned ∧
      callee.code[pc]? = some (.ret ok) ∧ out = restoreParents parents returned ∧
      ∀ (j : Nat) (r : ReadUse), ReadUse.Active p i r → args[j]? = some r.saved → (∀ w ∈ ws, w.position ≠ j) →
        ∀ v, liveAt (seen r.start).slots r.place = .ok v → (entrySlots callee actual)[j]? = some (some v) := by
  obtain ⟨a,b,s,j,ys,prep,ran,ret,eq⟩ := reply.worker target ordinary
  exact ⟨a,b,s,j,ys,prep,ran,ret,eq,fun _ _ h pos own _ v => t.prepared h pos own v prep⟩


end Vive.Compiler.Correspondence.Frame
