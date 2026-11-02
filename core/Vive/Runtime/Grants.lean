-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Std.Model

namespace Vive.Runtime.Service

open Standard (Ctx Local Shared)

/-- Resources supplied by the host of a closed program. Each named FIFO end
starts open on the same empty FIFO. An omitted end starts closed. -/
structure Grants where
  slots : Nat
  ends : Channel.Rights
  publication : Bool
  transaction : Bool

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

def Grants.initial (a : Grants) (id : Nat) : Local :=
  ((System.initial a.slots, {owned := a.ends}),
    granted a.publication {}, granted a.transaction (some id))

def Grants.shared (a : Grants) : Shared 3 :=
  (((), {ends := a.ends}), Publish.Raw.empty 3, {})

def Grants.territory (a : Grants) : Standard.Territory :=
  ((List.range a.slots, .both), granted a.publication (), granted a.transaction true)

end Vive.Runtime.Service
