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

private theorem here (resolved : p.findProc? name = some q)
    (saved : Provider.SavedPath p policy supply q initial child start ks) :
    Registered p (p.procs.map (·.decl.name)) child := by
  cases saved with
  | root => exact member resolved
  | push _ _ _ _ hit _ => exact member (Checked.findProc?_eq _ _ ▸ hit)

private theorem Watch.serial {p : Checked} {k : Watch p.records} (cert : Composition.Certificate src p name hosted)
    (resolved : p.findProc? name = some q) (argsOK : Composition.Inputs p.records q.decl args)
    (path : Provider.Current p policy (Composition.Supply p.records) q (entrySlots q args) f ks)
    (authority : k.carries post f.proc f.slots ks) (grants : permissions p (p.procs.map (·.decl.name)))
    (backed : valid m k.view) (ran : Machine.advance p policy f ks m = .ok next) : k.after post m next := by
  obtain ⟨_,_,_,_,values⟩ := Composition.suppliedCurrent cert resolved argsOK path
  refine Watch.advance authority (here resolved path.choose_spec.1)
    (fun _ _ live => values.typedSlot live) ?_ grants backed ran
  intro _ _ _ _ _ _ _ _ _ at_ target ready
  exact ⟨member (found target),(cert.prepare resolved argsOK path at_ target ready).arity⟩

/-- A callback can change its owned receiver. Only retained descriptors
    and access to the supplied byte regions constrain the foreign step. -/
def Confines (p : Checked) (oracle : Provider.Oracle σ) :=
  ∀ name q leaf, Machine.findProc p name = .ok q → q.decl.nativeLeaf = some leaf →
    ∀ args m state out next, Composition.Inputs p.records q.decl args → oracle leaf args m state out next →
      SameSlots q args out.slots ∧ Protected p.records q args m out.mem

private theorem protects {p : Checked} {k : Watch p.records}
    (ran : Provider.Execution p policy oracle f ks m first stop n last)
    (cert : Composition.Certificate src p name hosted) (resolved : p.findProc? name = some q)
    (typed : Composition.Inputs p.records q.decl args)
    (path : Provider.Current p policy (Composition.Supply p.records) q (entrySlots q args) f ks)
    (known : permissions p (p.procs.map (·.decl.name)))
    (outputs : Provider.Supplies p oracle (Composition.Supply p.records)) (host : Confines p oracle)
    (carried : k.carries post f.proc f.slots ks) (initial : valid m k.view) :
    k.guards m n := by
  induction ran with
  | @stop _ _ _ _ out _ _ step =>
    cases step with
    | ordinary run =>
      have effect := Watch.serial cert resolved typed path carried known initial run
      cases out <;> first | exact effect | exact effect.2
    | foreign call => cases call
  | next step rest ih =>
    have advanced := step.valid outputs path
    cases step with
    | ordinary run =>
      obtain ⟨next,change⟩ := Watch.serial cert resolved typed path carried known initial run
      exact Watch.trans change (ih advanced next change.1)
    | foreign call =>
      cases call with
      | dispatch site prepared found leaf reply =>
        have inputs := cert.prepare resolved typed path site found prepared
        obtain ⟨same,edits⟩ := host _ _ _ found leaf _ _ _ _ _ inputs reply
        obtain ⟨change,next⟩ := Watch.foreign known (here resolved path.choose_spec.1) site found leaf prepared
          same edits carried.current initial
        exact Watch.trans change (ih advanced (carried.next next) change.1)

theorem providerBytes (c : Composition.Certificate src p name hosted)
    (resolved : p.findProc? name = some q) (typed : Composition.Inputs p.records q.decl args)
    (known : permissions p (p.procs.map (·.decl.name)))
    (outputs : Provider.Supplies p oracle (Composition.Supply p.records)) (host : Confines p oracle)
    (ran : Provider.Execution p policy oracle (Machine.frame q args) [] m first out n last) :
    Protected p.records q args m n := by
  intro v ok
  let k : Watch p.records := ⟨v,offers p.records q args v.region⟩
  have entry_ := startShield (k := k) typed.arity (has_rights known (member resolved)) (fun _ h => h)
  exact protects ran c resolved typed ⟨_,.root,.entry⟩ known outputs host entry_ ok

theorem serialBytes (c : Composition.Certificate src p name)
    (resolved : p.findProc? name = some q) (typed : Composition.Inputs p.records q.decl args)
    (known : permissions p (p.procs.map (·.decl.name)))
    (ran : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (out,n)) :
    Protected p.records q args m n :=
  providerBytes (oracle := @Provider.closed Unit) c resolved typed known (fun _ _ _ _ _ _ _ _ _ _ no => no.elim)
    (fun _ _ _ _ _ _ _ _ _ _ _ no => no.elim) (Provider.Execution.of_exec (host := ()) ran)

end Vive.Core.Reference.Interleaving.Hosted
