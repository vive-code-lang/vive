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

abbrev ProviderReader (rule : ExternalRule p texts) :=
  (f : Member p texts) → (loc : String) → (ins : Instr) → Result (Option (PLift (Provided rule f loc ins)))

def noneProvided : ProviderReader (p := p) (texts := texts) disabled := fun _ _ _ => .ok none

end Vive.Core.Native.ViewC.Group
