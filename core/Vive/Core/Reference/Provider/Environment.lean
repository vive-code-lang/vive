-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Sound
import Vive.Core.Reference.Provider.Boundary

namespace Vive.Core.Reference.Provider
open FrameOccupancy

/-- Transfer a graph certificate to actual runs of an open module. The
    same theorem can serve as the handler obligation of another module. -/
theorem responds (cert : Composition.Certificate source p name hosted)
    (found : p.findProc? name = some q) (supplied : Supplies p oracle (Composition.Supply p.records)) :
    Responds p policy oracle q := by
  intro args mem state ok slots after final input ran
  obtain ⟨_,path,ret⟩ := ran.history supplied
  exact Composition.suppliedReturn cert found input path ret

/-- Each ordinary provider result comes from direct staging or a driver
    whose synchronous handler uses an independently supplied environment.
    Linked Vive workers can instead use their own graph correspondence. -/
def Boundary.reply (b : Boundary source p d) (policy : RunPolicy) (inner : Oracle σ)
    (args : Slots) (m : Memory) (state : σ) (out : Effect) (final : σ) : Prop :=
  match b.handler with
  | .plain _ => Contract (stored p.records) d args m out
  | .callback q _ _ => ∃ trace last staged,
      Invocations p policy inner d q args m state trace last out.mem final ∧
      Written (stored p.records) d out.ok staged ∧ out.slots = commit d last staged out.ok

theorem Boundary.supply (b : Boundary source p d) (answer : b.reply policy inner args m state out final)
    (nested : Supplies p inner (Composition.Supply p.records)) :
    Composition.Supply p.records d args out.ok out.slots := by
  unfold Boundary.reply at answer
  split at answer
  · exact answer.supply b.abi
  · rename_i q target cert _
    obtain ⟨_,_,_,calls,defined,frame⟩ := answer
    rw [frame]
    exact calls.supply target (responds cert target.found nested) b.abi defined

theorem closed_supplies (p : Checked) (supply : Supply) : Supplies p (closed : Oracle σ) supply := by
  intro _ _ _ _ _ _ _ _ _ _ impossible
  contradiction

/-- A host must satisfy the ABI of every declaration it implements.
    The conclusion is the same obligation used by checked caller proofs.
    There is no premise about a caller's returned frames. -/
theorem environment (nested : Supplies p inner (Composition.Supply p.records))
    (host : ∀ name q leaf, Machine.findProc p name = .ok q → q.decl.nativeLeaf = some leaf →
      ∀ args m state out final, oracle leaf args m state out final →
        ∃ b : Boundary source p q.decl, b.reply policy inner args m state out final) :
    Supplies p oracle (Composition.Supply p.records) := by
  intro name q leaf found native args m state out final ran
  obtain ⟨b,reply⟩ := host _ _ _ found native _ _ _ _ _ ran
  exact b.supply reply nested

end Vive.Core.Reference.Provider
