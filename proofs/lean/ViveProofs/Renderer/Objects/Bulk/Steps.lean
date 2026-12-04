-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Traverse

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine
variable (p : Pair h c)

/-- Before a shortcut, only a redirected edge can change the label. -/
inductive Aligned : Frame → Frame → Prop where
  | same : Aligned f f
  | entry : Aligned ⟨p.label,s,m⟩ ⟨p.gate.header,s,m⟩

inductive Next : Status → Status → Prop where
  | same : Next out out
  | entry : Next (.running ⟨p.label,s,m⟩) (.running ⟨p.gate.header,s,m⟩)

private theorem ordinary (site : Site p.label p.gate.header a b) :
    Next p ((a.bind (Block.eval vars s m base)).getD .undefined)
      ((b.bind (Block.eval vars s m base)).getD .undefined) := by
  cases site with
  | same => exact .same
  | jump => exact .entry
  | assign dst expr =>
    simp only [Option.bind,Block.eval,bind]
    cases expr.eval (lookup vars s) with
    | none => exact .same
    | some n =>
      dsimp only
      cases put vars s dst n.val with
      | none => exact .same
      | some _ => exact .entry

theorem shared (safe : Safe p.cycle base f) : Next p (Bulk.step h base f) (Machine.step c base f) := by
  have neq : f.label ≠ p.label := by
    intro eq
    exact safe.1 1 (by simp [Machine.execute,Machine.step,eq,p.cold])
  simp only [Bulk.step,p.parsed,if_neg neq,Machine.step,p.vars]
  exact ordinary p (p.site _ neq)

def Outside (i : Nat) (s t : Slots) := ∀ n, n ≠ i → s[n]? = t[n]?

theorem visible (agree : Outside p.cycle.temp s t) : Same c.worker.params.length s t :=
  fun i hi => agree i (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi p.cycle.privateTmp))

theorem enter (safe : Safe p.cycle base ⟨p.gate.header,s,m⟩) :
    Bulk.step h base ⟨p.label,s,m⟩ = .running ⟨p.gate.header,s,m⟩ ∨
    ∃ a b mem, Bulk.step h base ⟨p.label,s,m⟩ = .running ⟨p.gate.finish,a,mem⟩ ∧
      Path c base ⟨p.gate.header,s,m⟩ ⟨p.gate.finish,b,mem⟩ ∧ Outside p.cycle.temp a b := by
  obtain ⟨j,width,pos,geo⟩ := safe.2 0 _ rfl rfl
  change Position p.cycle j s j.first at pos
  simp only [Bulk.step,p.parsed,↓reduceIte,p.vars,Gate.enter,pos.job width,bind,Option.bind]
  by_cases accept : j.accepts base
  · obtain ⟨b,path,eq⟩ := finish (base := base) (geo accept) width pos
    exact .inr ⟨_,b,_,by simp [accept,pos.assign],path,eq⟩
  · exact .inl (by simp [accept])

include p in
private theorem tailStep (hit : h.fetch label = some b) :
    Bulk.step h base ⟨label,s,m⟩ = (b.eval h.worker.vars s m base).getD .undefined := by
  have neq : label ≠ p.label := by intro eq; rw [eq,p.absent] at hit; cases hit
  simp [Bulk.step,p.parsed,neq,Machine.step,hit]

include p in
/-- Every remaining hot label either jumps or returns. No instruction
    reads a slot that would differ after the skipped loads. -/
theorem tail (path : Reaches h (.ret true) label) :
    (∃ n, Bulk.execute h base n ⟨label,s,m⟩ = .returned true s m) ∧
    ∀ n, Bulk.execute h base n ⟨label,s,m⟩ = .returned true s m ∨
      ∃ l, Bulk.execute h base n ⟨label,s,m⟩ = .running ⟨l,s,m⟩ := by
  induction path with
  | here hit =>
    refine ⟨⟨1,by simp [Bulk.execute,tailStep p hit,Block.eval]⟩,?_⟩
    intro n; cases n with
    | zero => exact .inr ⟨_,rfl⟩
    | succ n => exact .inl (by simp [Bulk.execute,tailStep p hit,Block.eval])
  | jump hit _ ih =>
    obtain ⟨⟨k,done⟩,prefix_⟩ := ih
    refine ⟨⟨k+1,by simpa [Bulk.execute,tailStep p hit,Block.eval] using done⟩,?_⟩
    intro n; cases n with
    | zero => exact .inr ⟨_,rfl⟩
    | succ n => simpa [Bulk.execute,tailStep p hit,Block.eval] using prefix_ n

theorem ordinaryStep (safe : Safe p.cycle base f) :
    (∃ x y, Bulk.step h base f = .running x ∧ Machine.step c base f = .running y ∧
      Aligned p x y ∧ Safe p.cycle base y) ∨
    ∃ ok s m, Bulk.step h base f = .returned ok s m ∧ Machine.step c base f = .returned ok s m := by
  have rel := shared p safe
  have go : ∀ y, Machine.step c base f = .running y → Safe p.cycle base y := by
    intro y e
    exact safe.after (k := 1) (by simp [Machine.execute,e])
  have defined : Machine.step c base f ≠ .undefined := fun eq => safe.1 1 (by simp [Machine.execute,eq])
  have normal : ∀ s m, Machine.step c base f ≠ .fault s m := fun _ _ => step_noFault
  generalize Bulk.step h base f = x at *
  generalize Machine.step c base f = y at *
  cases rel with
  | entry => exact .inl ⟨_,_,rfl,rfl,.entry,go _ rfl⟩
  | same =>
    cases x with
    | running => exact .inl ⟨_,_,rfl,rfl,.same,go _ rfl⟩
    | returned => exact .inr ⟨_,_,_,rfl,rfl⟩
    | fault => exact (normal _ _ rfl).elim
    | undefined => exact (defined rfl).elim

end ViveProofs.Renderer.Objects.Bulk
