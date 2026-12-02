-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Backing
import Vive.Core.Reference.Provider.Prefix

/-! Explicit faults unwind the serial stack. A borrow at the root
    still bounds every write, including those before an unwind. -/
namespace Vive.Core.Reference.Interleaving.Hosted
open FrameOccupancy

private theorem member (resolved : p.findProc? name = some q) :
    Registered p (p.procs.map (·.decl.name)) q := by
  refine ⟨name,?_,resolved⟩
  rw [Checked.findProc?_eq] at resolved
  exact List.mem_map.mpr ⟨q,List.mem_of_find?_eq_some resolved,
    beq_iff_eq.mp (List.find?_some (p := fun z : CheckedProc => z.decl.name == name) resolved)⟩

private theorem here (root : Began src p names q args) (path : Current p policy q args f ks) :
    Site src p (p.procs.map (·.decl.name)) f := by
  have reached {child start ks}
      (saved : Provider.SavedPath p policy (Supply p) q (entrySlots q args) child start ks) :
      Registered p (p.procs.map (·.decl.name)) child := by
    cases saved with
    | root => obtain ⟨_,_,hit⟩ := root.registered; exact member hit
    | push _ _ _ _ hit _ => exact member (Checked.findProc?_eq _ _ ▸ hit)
  refine ⟨reached path.choose_spec.1,(root.frame path).1,?_,?_⟩
  · intro _ _ _ _ _ _ _ _ _ at_ target ready
    exact ⟨member (found target),(root.prepare path at_ target ready).arity⟩
  · intro _ _ _ gate left right
    obtain ⟨_,_,decl,⟨cert⟩⟩ := root.body
    obtain ⟨l,r,_⟩ := cert.dispatch decl root.valid path.typed gate left right
    exact ⟨⟨member (found left),l⟩,member (found right),r⟩

private theorem protects {p : Checked} {k : Watch p.records}
    (ran : Provider.Execution p policy (@Provider.closed Unit) f ks m first stop n last)
    (root : Began src p names q args) (path : Current p policy q args f ks)
    (known : permissions p (p.procs.map (·.decl.name)))
    (carried : k.carries post f.proc f.slots ks) (initial : valid m k.view) :
    k.guards m n := by
  induction ran with
  | @stop _ _ _ _ out _ _ step =>
    cases step with
    | ordinary run =>
      have effect := Watch.machine carried (here root path) known initial run
      cases out <;> first | exact effect | exact effect.2
    | foreign call => cases call
  | next step rest ih =>
    have advanced := step.valid (supplied := Supply p) (fun _ _ _ _ _ _ _ _ _ _ no => no.elim) path
    cases step with
    | ordinary run =>
      obtain ⟨next,change⟩ := Watch.machine carried (here root path) known initial run
      exact Watch.trans change (ih advanced next change.1)
    | foreign call => cases call; contradiction

theorem serialBytes (c : Composition.Certificate src p name)
    (resolved : p.findProc? name = some q) (typed : Composition.Inputs p.records q.decl args)
    (plain : q.decl.nativeLeaf.isSome = false) (known : permissions p (p.procs.map (·.decl.name)))
    (ran : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (out,n)) :
    Protected p.records q args m n := by
  intro v ok
  let k : Watch p.records := ⟨v,offers p.records q args v.region⟩
  have input : Began src p c.names q args := ⟨⟨name,c.root,resolved,⟨allowProviders c⟩⟩,plain,typed⟩
  have entry_ := startShield (k := k) typed.arity (has_rights known (member resolved)) (fun _ h => h)
  exact protects (Provider.Execution.of_exec (host := ()) ran) input ⟨_,.root,.entry⟩ known entry_ ok

end Vive.Core.Reference.Interleaving.Hosted

