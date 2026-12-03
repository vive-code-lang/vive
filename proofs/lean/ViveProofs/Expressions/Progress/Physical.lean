-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Inputs
import Vive.Core.Typing
import Vive.Compiler.Correspondence.Lexical.Owned.Representation
import Vive.Core.Reference.Provider.Calls

/-! Concrete serial operations advance at each typed control point.
    A provider supplies the primitive reply at an external call.
    Core text comparison needs a separate backing-region invariant. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
open FrameOccupancy.Composition (Inputs)

def ordinary : Instr → Bool
  | .step op .. => Typed.machineOp op && !(op matches .host (.textEq ..))
  | _ => true

structure Worker (g : Checked) (root : String) : Prop where
  typed : ∃ n, Typing.WellTyped g root n
  forms : Lexical.Owned.Available g
  sites : ∀ q ∈ g.procs, q.code.all ordinary = true

def certify (g : Checked) (root : String) : Result (PLift (Worker g root)) := do
  let ⟨n,ok⟩ ← (Typing.certify g root).mapError (·.reason)
  if forms : Lexical.Owned.Available g then
    if sites : ∀ q ∈ g.procs, q.code.all ordinary = true then
      return ⟨⟨⟨n,ok⟩,forms,sites⟩⟩
    throw "the graph contains an operation requiring a separate progress invariant"
  throw "the selected graph lacks concrete record and dispatch evidence"

namespace Worker
variable (model : Worker p name)
include model

private theorem serial (typed : Typing.WellTyped p name n) : Typed.Sequential p name n := by
  intro q pc op y z reach site
  have known := (Typing.reachable_typed typed reach.reached).1
  exact (Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp (model.sites q known) _ (Array.mem_of_getElem? site))).1

private theorem available {f : Machine.Frame} (known : f.proc ∈ p.procs) : Typed.TextAt f m := by
  intro op y z site
  have no := (Bool.and_eq_true_iff.mp (Array.all_eq_true'.mp (model.sites f.proc known) _ (Array.mem_of_getElem? site))).2
  unfold Typed.TextRegions
  split
  · contradiction
  · trivial

theorem prepared (lookup : p.findProc? name = some q) (inputs : Inputs p.records q.decl args)
    (supplied : Provider.Supplies p oracle (Typed.Reply p.records))
    (run : Provider.Prefix p policy oracle q args m host f stack mem state) :
    Typed.Progress p policy f stack mem := by
  obtain ⟨n,typed⟩ := model.typed
  have concrete : Typed.Instantiated p name n := model.forms.1.instantiated typed
  obtain ⟨_,active⟩ := Typed.prefix_typed typed (model.forms.2.1.dispatch typed concrete)
    concrete model.forms.2.2.1 model.forms.2.2.2.1 (model.forms.noFinish typed) lookup inputs supplied run
  have known := (Typing.reachable_typed typed active.position.reached).1
  exact active.progress typed model.forms.2.2.1 concrete (model.serial typed) (model.available known)

end Worker

end ViveProofs.Expressions.Progress
