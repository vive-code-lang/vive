-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Routing

/-! A source call to a synchronous native leaf is a separate
    obligation from an ordinary worker transition. Its certificate
    can identify a provider adapter and the exact argument routes.
    The default group reader accepts ordinary workers only. -/
namespace Vive.Core.Native.ViewC.Group
variable {p : Checked} {texts : List String}

abbrev ExternalRule (p : Checked) (texts : List String) :=
  Member p texts → String → CheckedProc → List Nat → List CallWindow → Nat → Nat → Prop

def disabled : ExternalRule p texts := fun _ _ _ _ _ _ _ => False

inductive Provided (rule : ExternalRule p texts) (f : Member p texts) (loc : String) : Instr → Prop where
  | call (resolved : p.findProc? name = some q) (native : q.decl.nativeLeaf.isSome) (callback : q.decl.callback.isNone)
      (proof : rule f loc q ids ws y n) : Provided rule f loc (.step (.call name [] ids ws) y n)

theorem Provided.impossible (s : Provided disabled f loc ins) : False := by
  cases s with | call _ _ _ h => exact h

/-- Capture the prepared handler tables once when selecting a protocol. -/
structure ProviderReader (rule : ExternalRule p texts) where
  site : (f : Member p texts) → (loc : String) → (ins : Instr) → Result (Option (PLift (Provided rule f loc ins)))

/-- Resolve the same external call for each ABI. Its binder checks the
    handler, arguments and both continuations against the emitted C. -/
@[inline] def provided {rule : ExternalRule p texts}
    (bindSite : ∀ q, p.findProc? q.decl.name = some q → ∀ f loc xs ws y n, Result (Option (PLift (rule f loc q xs ws y n)))) :
    ProviderReader rule := ⟨fun f loc i =>
  match i with
  | .step (.call name [] xs ws) y n => match hit : p.findProc? name with
    | some q => do
      if ext : q.decl.nativeLeaf.isSome ∧ q.decl.callback.isNone then
        have sel : p.findProc? q.decl.name = some q := by
          have h : p.procs.find? (·.decl.name == name) = some q := by simpa using hit
          have eq : q.decl.name = name := by simpa using List.find?_some h
          rwa [eq]
        let bound ← bindSite q sel f loc xs ws y n
        return bound.map fun b => ⟨.call hit ext.1 ext.2 b.down⟩
      return none
    | none => .ok none
  | _ => .ok none⟩

def noneProvided : ProviderReader (p := p) (texts := texts) disabled := ⟨fun _ _ _ => .ok none⟩

end Vive.Core.Native.ViewC.Group
