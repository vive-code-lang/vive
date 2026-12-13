-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Image
import ViveProofs.Renderer.Objects.Step

namespace ViveProofs.Renderer.Objects
open Vive Core Reference Native ObjectC.Machine
open C.Objects.Machine (Block)
open Reference.Typed
variable {q : CheckedProc} {ctx : Scope} {op : Core.Op}

def extra : Core.Op → Bool
  | .object .. | .endLoans .. | .scalar .. | .move .. | .equalViews .. | .openWindow .. => true
  | _ => false

def atomic (op : Core.Op) := Views.atom op || extra op

private theorem plainAllowed : plain ctx (.step op y n) b → atomic op := by
  cases op <;> first | exact fun _ => rfl | (cases b <;> exact False.elim)

theorem allowed (rule : Rule q pc ctx (.step op y n) b) : atomic op := by
  cases rule with
  | load | object | integer | move | decided => rfl
  | compute w _ _ => rw [←w.same]; cases w.formula <;> rfl
  | plain h => exact plainAllowed h

private theorem selected {pc : Nat} (b : Instructions q rs w) (fetch : q.code[pc]? = some (.step op y n)) : atomic op := by
  obtain ⟨_,_,rule⟩ := b.site fetch
  exact allowed rule

private theorem single (named : p.findProc? root = some proc) (fit : Instructions proc p.records w) (here : Core.Typing.Reached p root notes q pc) : q = proc := by
  induction here with
  | enter found => exact Option.some.inj (found.symm.trans named)
  | next _ _ _ ih => exact ih
  | callback _ site _ _ _ _ ih | call _ site _ _ ih =>
    rw [ih] at site
    have := selected fit site
    contradiction

theorem dispatch (named : p.findProc? root = some proc) (fit : Instructions proc p.records w) : Dispatch p root notes := by
  constructor
  intro q pc nm ts ids ws y n callee reach site
  rw [single named fit reach.reached] at site
  have := selected fit site
  contradiction

private theorem extra_preserve (h : extra op) : Preserves env op := by
  intro f slots policy m out state types reads ran
  cases pass : out.ok
  · exact state.refused ran pass
  cases op <;> try contradiction
  case object => exact state.objects types.1 ran pass reads (by unfold Fresh; intros; trivial)
  case scalar => simpa only [pass] using state.scalar types reads ran
  case move | endLoans | equalViews | openWindow => exact state.simple types.1 reads ran pass rfl (by unfold Fresh; intros; trivial)

theorem active (ok : atomic op) (typed : Core.Typing.WellTyped p root notes) (call : Dispatch p root notes)
    (here : Active p root notes policy q start pc slots) (fetch : q.code[pc]? = some (.step op y n)) :
    ∃ effect, runOp policy slots m op = .ok effect ∧ Active p root notes policy q start (if effect.ok then y else n) effect.slots := by
  rcases Bool.or_eq_true_iff.mp ok with plain | added
  · exact Views.activeStep plain typed call here fetch
  obtain ⟨types,reads⟩ := local_operands typed here.position.reached fetch
  have st := here.physical.retire op
  have possible : ∃ effect, runOp policy slots m op = .ok effect := by
    cases op <;> try contradiction
    case object => exact (st.forget.facts (args := #[])).runs (.inr (.inl (object_inputs types reads)))
    case openWindow => exact (st.forget.facts (args := #[])).runs (.inr (.inl (series_inputs types reads)))
    case equalViews => exact (st.forget.facts (args := #[])).runs (.inr (.inl (equal_views types reads)))
    case scalar => exact (st.forget.facts (args := #[])).runs (scalar_inputs types reads)
    case move src dst =>
      have refs := sources reads
      operand_facts at refs
      apply (st.forget.facts (args := #[])).runs (op := .move src dst)
      right; right; left
      simp [FrameOccupancy.Composition.ProductOperands,refs,FrameOccupancy.Composition.Fact.present]
    case endLoans => exact ⟨_,rfl⟩
  obtain ⟨effect,run⟩ := possible
  exact ⟨effect,run,here.op typed call fetch run (extra_preserve added st types reads run)⟩

end ViveProofs.Renderer.Objects
