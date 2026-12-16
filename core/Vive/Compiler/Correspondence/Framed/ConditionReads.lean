-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Answers

/-! A direct word on the left of a comparison is inspected at the
    beginning of that operand. Its value at the decisive comparison
    is the same even when evaluating the right side edited its place. -/
namespace Vive.Compiler.Correspondence.Framed.Condition
open Core.Reference
open Frame.Order (Edge Checkpoint)
open Leaf (Inside)

private abbrev edge (c : Context) :=
  Edge c.program.graph c.proc.decl c.program.read (Frame.Order.allowed c.program.script) c.policy

private theorem Context.Step.edge {c : Context} (h : c.Step a b) :
    a.events <+: b.events ∧ ((a.index = b.index ∧ a.slots = b.slots) ∨ Condition.edge c a.index a.slots b.index b.slots) := by
  have step := h.source
  obtain ⟨_,_,_,_⟩ := a
  obtain ⟨_,_,_,_⟩ := b
  cases step with
  | stay => exact ⟨by simp,.inl ⟨rfl,rfl⟩⟩
  | jump hit => exact ⟨by simp,.inr (.jump hit)⟩
  | act hit run => exact ⟨⟨_,rfl⟩,.inr (.act hit run)⟩
  | localTransfer ok run => exact ⟨⟨_,rfl⟩,.inr (.insert (Frame.Order.emitted_iff.mp ok).1 run)⟩

private theorem Leaf.Inside.start {l : Leaf} (trace : Inside c l a b) :
    Inside c l a a ∧ a.index = l.term.2.first ∧ a.events <+: b.events := by
  induction trace with
  | entry h start valid => exact ⟨.entry h start valid,start,by simp⟩
  | next _ step _ ih => exact ⟨ih.1,ih.2.1,ih.2.2.trans step.edge.1⟩

/-- Recover a checkpoint within this particular operand visit, even
    when the worker evaluated the same condition in an earlier loop. -/
theorem Leaf.Inside.earlier {c : Context} {l : Leaf} {mark : Checkpoint} (trace : Inside c l a b)
    (first : l.term.2.first ≤ mark.first) (known : mark.Valid c.proc.decl.slots.length (edge c))
    (live : mark.live b.index) :
    ∃ v, Inside c l a v ∧ v.index = mark.first ∧ v.events <+: b.events ∧
      mark.value b.index b.slots = mark.value mark.first v.slots := by
  induction trace with
  | entry h i inside =>
    have at_ := Nat.le_antisymm (i ▸ first) live.1
    exact ⟨_,.entry h i inside,at_,by simp,by rw [at_]⟩
  | @next past now prior step loc ih =>
    by_cases eq : now.index = mark.first
    · exact ⟨_,.next prior step loc,eq,by simp,by rw [eq]⟩
    obtain ⟨pre,motion⟩ := step.edge
    have h : mark.live past.index ∧ mark.value now.index now.slots = mark.value past.index past.slots := by
      rcases motion with ⟨pc,slots⟩|progress
      · rw [pc,slots]
        exact ⟨live,rfl⟩
      · exact known (prior.seen.1.size.trans c.width) progress (by have := live.1; omega) live.2
    obtain ⟨v,was,pos,pref,eq⟩ := ih h.1
    exact ⟨v,was,pos,pref.trans pre,h.2.trans eq⟩

private theorem Leaf.Inside.readBefore {c : Context} {r : Frame.ReadUse} (trace : Inside c l a b)
    (member : r ∈ c.program.script.reads) (first : l.term.2.first ≤ r.start)
    (passed : r.start < b.index) (last : b.index ≤ r.stop) :
    ∃ v, Inside c l a v ∧ v.index = r.start ∧ v.events <+: b.events ∧
      readArg v.slots (.reg r.place) = readArg b.slots (.reg r.saved) := by
  have valid : r.lifetime.point.Valid c.proc.decl.slots.length (edge c) :=
    (c.held r member).point (dec := c.proc.decl) (policy := c.policy) member
  obtain ⟨v,at_,pos,pref,eq⟩ := trace.earlier (mark := r.lifetime.point) first valid ⟨Nat.le_of_lt passed,last⟩
  refine ⟨v,at_,pos,pref,?_⟩
  have prev : b.index ≠ r.start := Nat.ne_of_gt passed
  simp only [Frame.Lifetime.point,Frame.ReadUse.lifetime,prev,↓reduceIte,Frame.Lifetime.Mode.loaded,Frame.Lifetime.content] at eq
  simp only [readArg,eq]

private theorem Words.Preserved.read {c : Context} (trace : Inside c l a b)
    (h : Preserved c.program.script l.term.2.first b.index src held) :
    ∃ v, Inside c l a v ∧ v.index = l.term.2.first ∧ v.events <+: b.events ∧ readArg v.slots src = readArg b.slots held := by
  rcases h with ⟨rfl,same | lit⟩ | ⟨r,member,rfl,rfl,passed,last,start | ⟨early,setup⟩⟩
  · exact ⟨b,trace,same.symm,by simp,rfl⟩
  · obtain ⟨old,first,pre⟩ := trace.start
    exact ⟨_,old,first,pre,by cases src with | lit _ => rfl | reg _ => contradiction⟩
  · simpa only [start] using trace.readBefore member (Nat.le_of_eq start.symm) passed last
  · obtain ⟨u,past,pos,pref,val⟩ := trace.readBefore member (Nat.le_of_lt early) passed last
    obtain ⟨v,seen,loc,pre,eq⟩ := past.readBefore setup (Nat.le_refl _) (pos ▸ early) (Nat.le_of_eq pos)
    exact ⟨v,seen,loc,pre.trans pref,eq.trans val⟩

def Words.Original (w : Words) (c : Context) (l : Leaf) (start at_ : Position) :=
  (∀ key, (w.operands l.term.1).1 = some key →
    ∃ src held v, Capture.operand c.program.script key = .ok src ∧ Capture.operand c.program.script w.left = .ok held ∧
      Inside c l start v ∧ v.index = l.term.2.first ∧ v.events <+: at_.events ∧ readArg v.slots src = readArg at_.slots held) ∧
  (∀ key, (w.operands l.term.1).2 = some key → w.right = key)

private theorem Words.Sources.original {w : Words} {l : Leaf} {c : Context} (trace : Inside c l a b)
    (ok : w.Sources l.term.1 c.program.script l.term.2.first b.index) : w.Original c l a b := by
  refine ⟨fun n h => ?_,fun n h => ok.2 n (by simp [h])⟩
  have origin := ok.1 n (by simp [h])
  unfold Before at origin
  split at origin
  · rename_i src held found current
    obtain ⟨v,was,loc,pre,eq⟩ := origin.read trace
    exact ⟨src,held,v,found,current,was,loc,pre,eq⟩
  · contradiction

theorem Leaf.Run.original {l : Leaf} {c : Context} (valid : l.Valid root c.program) (words : l.term.2.words? = some w)
    (ran : Run c root l a (some v) b) :
    w.operator = relation l.term.1 ∧ ∃ t, Inside c l a t ∧ c.Step t b ∧ w.Truth c.program.script t.slots v ∧
      w.Original c l a t := by
  obtain ⟨i,rev,test,src,agree,origin⟩ := Atom.test valid.2.1 words
  obtain ⟨u,ok,past,step,pos,act,rfl⟩ := ran.tested test
  obtain ⟨_,_,_,_,hit,did,_⟩ := act
  rw [pos] at hit
  rw [←pos] at origin
  exact ⟨src,u,past,step,Words.correct agree hit did,origin.original past⟩

end Vive.Compiler.Correspondence.Framed.Condition
