-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Runtime.Inputs
import Vive.Std.Rules

/-! The initial grant and the obligations on either exit of a closed service. -/

namespace Vive.Runtime.Service

open Standard (Ctx)

def granted (enabled : Bool) (value : α) : Option α :=
  if enabled then some value else none

def Grants.ofEntry (t : Ctx) : Grants :=
  ⟨t.1.1.length, t.1.2, t.2.1.isSome, t.2.2.isSome⟩

def Grants.entry (a : Grants) : Ctx :=
  ((List.replicate a.slots .vacant, a.ends),
    granted a.publication .root, granted a.transaction (.live .fresh))

def Grants.terminal (a : Grants) (t : Ctx) : Prop :=
  System.Kind.owner ∉ t.1.1 ∧ t.1.2 = {} ∧
  t.2.1 = granted a.publication .observed ∧ t.2.2 = granted a.transaction .settled

private instance (a : Grants) (t : Ctx) : Decidable (a.terminal t) := by
  unfold Grants.terminal; infer_instance

end Vive.Runtime.Service
