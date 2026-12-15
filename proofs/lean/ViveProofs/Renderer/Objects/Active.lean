-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Image
import ViveProofs.Renderer.Objects.Step
import ViveProofs.Renderer.Objects.Group.Singles

namespace ViveProofs.Renderer.Objects
open Vive Core Reference Native ObjectC.Machine
open C.Objects.Machine (Block)
open Reference.Typed
variable {q : CheckedProc} {ctx : Scope} {op : Core.Op}

private theorem plainAllowed : plain ctx (.step op y n) b → Views.atom op := by
  cases op <;> first | exact fun _ => rfl | (cases b <;> exact False.elim)

theorem allowed (rule : Rule q pc ctx (.step op y n) b) : Views.atom op := by
  cases rule with
  | object | integer | decided => rfl
  | assign _ _ _ _ kind => rcases kind with rfl | rfl <;> rfl
  | compute w _ _ => rw [←w.same]; cases w.formula <;> rfl
  | plain h => exact plainAllowed h

theorem activeClause (rule : Clause p q pc ctx (.step op y n) b) : Views.atom op := by
  cases rule with
  | ordinary ok => exact allowed ok
  | divides => rfl
  | single _ _ pass => exact Group.supported pass

private theorem selected {pc : Nat} (b : Instructions q p w) (fetch : q.code[pc]? = some (.step op y n)) : Views.atom op := by
  obtain ⟨_,_,rule⟩ := b.site fetch
  exact activeClause rule

private theorem single (named : p.findProc? root = some proc) (fit : Instructions proc p w) (here : Core.Typing.Reached p root notes q pc) : q = proc := by
  induction here with
  | enter found => exact Option.some.inj (found.symm.trans named)
  | next _ _ _ ih => exact ih
  | callback _ site _ _ _ _ ih | call _ site _ _ ih =>
    rw [ih] at site
    have := selected fit site
    contradiction

theorem dispatch (named : p.findProc? root = some proc) (fit : Instructions proc p w) : Dispatch p root notes := by
  constructor
  intro q pc nm ts ids ws y n callee reach site
  rw [single named fit reach.reached] at site
  have := selected fit site
  contradiction

end ViveProofs.Renderer.Objects
