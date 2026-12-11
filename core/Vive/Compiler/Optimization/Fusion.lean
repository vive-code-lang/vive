-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Inlined
import Vive.Compiler.Optimization.Local
import Vive.Core.Optimize.PredicateBranches

/-! The emitter can select a literal without entering either of the
two assignments. Replay the chosen arm and its final jump when the
optimized graph represents the complete region by a single select. -/

namespace Vive.Compiler.Optimization
open Core Reference Reference.Machine

def external (p : Checked) (name : String) := (p.findProc? name).any (·.decl.nativeLeaf.isSome)

def opaqueCall (p : Checked) : Instr → Bool
  | .step (.call name ..) .. => external p name
  | _ => false

namespace Omission
open FrameOccupancy.Composition

def Replay (omitted : Option Nat) (before projected actual : Slots) : Prop :=
  match omitted with
  | none => actual = projected
  | some d => projected = before ∧ ∃ v : UInt64, actual = before.set! d (some (.word v))

def Safe (omitted : Option Nat) (facts : Point) (mask : Hidden) : Prop :=
  match omitted with
  | none => True
  | some d => d ∈ mask ∧ inactive facts.shape.get[d]!

instance (d facts mask) : Decidable (Safe d facts mask) := by cases d <;> unfold Safe <;> infer_instance

theorem Replay.agree (h : Replay d before projected actual) (safe : Safe d facts mask)
    (known : Holds facts before) (match_ : Agree mask projected t) : Agree mask actual t := by
  cases d with
  | none => cases h; exact match_
  | some d =>
    obtain ⟨rfl,v,rfl⟩ := h
    obtain ⟨_,typed⟩ := known.typed
    exact (Hidden.write mask (v := .word v) (by funext m; simp [release]) (inert_of_inactive (typed.slot d) safe.2) safe.1).trans match_

end Omission

/-- A summary of an ordinary source sequence. Executing the action
reproduces its slots, memory and continuation in one instruction. -/
structure Expansion (p : Checked) (q : CheckedProc) (facts : Point) (ins : Instr) where
  action : Op
  yes : Nat
  no : Nat
  omitted : Option Nat := none
  internal : opaqueCall p ins = false
  replay : ∀ {pc slots stack m policy out}, q.code[pc]? = some ins → slots.size = facts.shape.get.size → Holds facts slots →
    runOp policy slots m action = .ok out →
    ∃ f ks n actual, advance p policy ⟨q,pc,slots⟩ stack m = .ok (.next f ks n) ∧
      Segment p policy f ks n ⟨q,if out.ok then yes else no,actual⟩ stack out.mem ∧
      Omission.Replay omitted slots out.slots actual

variable {facts : Point}

def Expansion.inlined (plan : InlineAccess.Expansion p name args facts.shape.get.size) :
    Expansion p q facts (.step (.call name [] args []) y n) where
  action := plan.action
  yes := y
  no := n
  internal := by simp only [opaqueCall,external,plan.resolved,Option.any_some,plan.local_,Option.isSome_none]
  replay := by
    intro pc s ks m policy out site valid _ run
    obtain ⟨f,stack,opened,seq⟩ := plan.expand (f := ⟨q,pc,s⟩) (stack := ks) valid site run
    exact ⟨f,stack,m,_,opened,seq,rfl⟩

variable {form : LiteralBranches.Form}

def selection (sel : LiteralBranches.Select q y n form) (fn : Cmp) (a b : Arg) : Op :=
  .select fn sel.onTrue.dst a b (form.arg sel.onTrue.value) (form.arg sel.onFalse.value)

def selected (sel : LiteralBranches.Select q y n) (fn : Cmp) (a b : Arg) : Instr :=
  .step (selection sel fn a b) sel.onTrue.finish sel.onTrue.finish

private theorem last (hop : CheckedProc.DirectOrJump q pc finish) :
    Segment p policy ⟨q,pc,s⟩ ks m ⟨q,finish,s⟩ ks m := by
  cases hop with
  | stay => exact .nil
  | jump hit =>
    refine .cons ?_ .nil
    simp only [advance,hit,pure,Except.pure]

private theorem written (arm : LiteralBranches.Arm q pc form) (read : readArg s (form.arg arm.value) = .ok x) :
    Segment p policy ⟨q,pc,s⟩ ks m ⟨q,arm.finish,s.set! arm.dst (some (.word x))⟩ ks m := by
  obtain ⟨next,_,site,tail⟩ := arm.source
  refine .cons ?_ (last tail)
  simp [advance,site,runOp,read,pure,Except.pure,bind,Except.bind]

def Expansion.literals (sel : LiteralBranches.Select q y n form) :
    Expansion p q facts (.step (.cmp fn a b) y n) where
  action := selection sel fn a b
  yes := sel.onTrue.finish
  no := sel.onTrue.finish
  internal := rfl
  replay := by
    intro pc s ks m policy out site _ _ raw
    obtain ⟨u,left,next⟩ := Result.bind_ok raw
    obtain ⟨v,right,pick⟩ := Result.bind_ok next
    let j := if fn.eval u v then y else n
    have first : advance p policy ⟨q,pc,s⟩ ks m = .ok (.next ⟨q,j,s⟩ ks m) := by
      simp [advance,site,runOp,left,right,j,bind,Except.bind,pure,Except.pure]
    refine ⟨_,_,_,_,first,?_,rfl⟩
    dsimp only at pick
    obtain ⟨_,read,ret⟩ := Result.bind_ok pick
    cases ret
    cases h : fn.eval u v <;> simp only [h,Bool.false_eq_true,↓reduceIte] at read
    · simpa [j,h,sel.sameSlot,sel.sameFinish] using (written (p := p) (s := s) sel.onFalse read)
    · simpa [j,h] using (written (p := p) (s := s) sel.onTrue read)

private theorem stored {s : Slots} (v : UInt64) (inside : d < s.size) :
    readArg (s.set! d (some (.word v))) (.reg d) = .ok v := by
  simp [readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,inside,
    bind,Except.bind,pure,Except.pure]

private theorem lit (s : Slots) (x : UInt64) : readArg s (.lit x) = .ok x := rfl

private theorem unchanged {s : Slots} {a : Arg} (other : a ≠ .reg d) (v : UInt64) :
    readArg (s.set! d (some (.word v))) a = readArg s a := by
  cases a with
  | lit _ => rfl
  | reg i =>
    have h : d ≠ i := fun e => other (by rw [e])
    simp [readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,h,Ne.symm h]

private theorem consumed (c : PredicateBranches.Consumer q src d)
    (read : readArg s (.reg d) = .ok v) (rhs : readArg s c.test.other = .ok w) :
    Segment p policy ⟨q,src,s⟩ ks m ⟨q,c.target v w,s⟩ ks m := by
  apply Segment.append (last c.path)
  refine .cons ?_ .nil
  obtain ⟨site,hop,⟨cmp,op,side⟩,y,n,hit⟩ := c
  change readArg s op = .ok w at rhs
  cases side <;>
    simp [advance,hit,PredicateBranches.Test.op,PredicateBranches.Test.eval,PredicateBranches.Consumer.target,
      runOp,read,rhs,bind,Except.bind,pure,Except.pure]

-- Constants can have replaced either select arm or the comparison bound.
-- Recover those words from the original frame before replaying both steps.
private abbrev Known (facts : Point) (a : Arg) :=
  {v : UInt64 // ∀ {s}, Holds facts s → readArg s a = .ok v}

open Correspondence.Frame in
private def known? (facts : Point) (a : Arg) : Option (Known facts a) :=
  match h : Homes.original facts.copies.get a with
  | .lit v => some ⟨v,by
      intro s held
      rw [← (Homes.original_reads held.words a).1,h]
      rfl⟩
  | _ => none

private def Expansion.predicate (c : PredicateBranches.Consumer q next d) (room : d < facts.shape.get.size)
    (t : Known facts a) (n : Known facts b) (w : Known facts c.test.other) (apart : c.test.other ≠ .reg d) :
    Expansion p q facts (.step (.select cmp d x y a b) next alt) where
  action := .cmp cmp x y
  yes := c.target t.val w.val
  no := c.target n.val w.val
  omitted := some d
  internal := rfl
  replay := by
    intro pc s ks m policy out site bound known raw
    obtain ⟨u,left,rest⟩ := Result.bind_ok raw
    obtain ⟨v,right,ret⟩ := Result.bind_ok rest
    cases ret
    let value := if cmp.eval u v then t.val else n.val
    let actual := s.set! d (some (.word value))
    have first : advance p policy ⟨q,pc,s⟩ ks m = .ok (.next ⟨q,next,actual⟩ ks m) := by
      cases h : cmp.eval u v <;>
        simp [advance,site,runOp,left,right,t.property known,n.property known,h,value,actual,bind,Except.bind,pure,Except.pure]
    have read := stored value (s := s) (bound.symm ▸ room)
    have other := (unchanged apart value).trans (w.property known)
    refine ⟨_,_,_,actual,first,?_,rfl,value,rfl⟩
    have tail := consumed (p := p) (policy := policy) (ks := ks) (m := m) c read other
    cases h : cmp.eval u v <;> simpa [actual,value,h] using tail

def Expansion.predicate? (p : Checked) (q : CheckedProc) (facts : Point) (cmp : Cmp) (d : Nat)
    (x y a b : Arg) (next alt : Nat) : Option (Expansion p q facts (.step (.select cmp d x y a b) next alt)) := do
  let c ← PredicateBranches.consumer? q next d
  if h : d < facts.shape.get.size ∧ c.test.other ≠ .reg d then
    return Expansion.predicate c h.1 (← known? facts a) (← known? facts b) (← known? facts c.test.other) h.2
  none

end Vive.Compiler.Optimization
