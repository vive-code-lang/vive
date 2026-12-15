-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.InstructionStep
import ViveProofs.Renderer.Views.Packed
import ViveProofs.Renderer.Views.Comparison

namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Native
open C.Views (Vars Block)
variable {vars : Vars} {m : Memory} {s : Slots} {c : C.Views.Slots} {b : Block}

/-- Primitives with a typed Reference successor in both byte and object workers. -/
def atom : Op → Bool
  | .object .. | .endLoans .. | .borrow .. | .scalar .. | .equalViews .. | .openWindow .. => true
  | .move .. | .drop .. | .clear .. | .cmp .. | .set .. | .bin .. | .divmod .. | .lookup .. | .select .. | .countZeros .. | .len .. | .byteLoad .. | .byteStore .. => true
  | _ => false

theorem byteAtom (rule : ViewC.byteWith bnd fits vars cond_ t op) : atom op := by
  cases op <;> first | rfl | exact False.elim rule

theorem packedAtom (rule : ViewC.packedWith bounds size vars y n t op projected) : atom op := by
  cases op <;> first | rfl | exact False.elim rule.2.2.2

theorem atomic (rule : ViewC.operation vars y n op b) : atom op := by
  cases b <;> try exact False.elim rule
  case byte => exact byteAtom rule.2.2
  case packed => exact packedAtom rule
  case assign => cases op <;> first | rfl | exact False.elim rule.2
  case jump | branch | equal => cases op <;> first | rfl | exact False.elim rule

private theorem compareStep (h : Storage vars.length m s c homes) [Named homes vars]
    (dst : C.Views.word? vars target = some i) (left : C.Views.view? vars src = some a)
    (right : C.Views.view? vars other = some j)
    (ran : runOp policy s m (.equalViews i a j) = .ok effect) :
    Follows (.equal target src other (C.label y)) vars m c y n effect homes := by
  obtain ⟨flag,comp,done⟩ := Result.bind_ok ran
  obtain ⟨_,read,more⟩ := Result.bind_ok comp
  have named := Named.named (homes := homes) a (C.Views.named_index (Option.filter_eq_some.mp left).1)
  obtain ⟨_,found,held⟩ := h.paired (Workers.live_cell read) (fun _ _ => named)
  cases held <;> try {simp [readSlice,read,bind,Except.bind] at more}
  case view d v enc live =>
    have got : C.Views.getView vars c src = some d := by simp [C.Views.getView,left,C.Views.readView,found]
    obtain ⟨_,read',_⟩ := Result.bind_ok more
    obtain ⟨_,get,_,enc',live'⟩ := h.binding read' right
    have agrees := Library.Bytes.Order.Guard.result ⟨_,_,m⟩ read read'
    have eq := Except.ok.inj (agrees.symm.trans comp)
    cases done
    refine ⟨_,?_,h.updated (number_bound (wide dst).1) .word,.assign _ _⟩
    simp [Block.eval,got,get,compareBytes enc enc' live live',eq,h.target dst]

theorem follows (h : Storage vars.length m s c homes) [Named homes vars] (layout : Descriptors vars s) (rule : ViewC.operation vars y n op b)
    (ran : runOp policy s m op = .ok effect) : Follows b vars m c y n effect homes := by
  cases b <;> try exact False.elim rule
  case jump =>
    cases op <;> try exact False.elim rule
    case drop =>
      obtain ⟨v,live,e⟩ := Result.bind_ok ran
      cases e
      rw [h.release live,rule]
      exact cleared h _
    case clear =>
      cases ran
      rw [rule]
      exact cleared h _
  case assign =>
    rw [rule.1]
    exact assignments h layout rule.2 ran
  case branch =>
    cases op <;> try exact False.elim rule
    rw [rule.1,rule.2.1]
    exact branch h rule.2.2 ran
  case byte => exact byteSteps h rule.2.2 rule.1 rule.2.1 ran
  case packed => exact (Packed.transfer h rule (by simp) (by simp) ran).follows
  case equal =>
    cases op <;> try exact False.elim rule
    rw [rule.1]
    exact compareStep h rule.2.1 rule.2.2.1 rule.2.2.2 ran

end ViveProofs.Renderer.Views
