-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases

/-! One resize operation either retains the offered owner on refusal
    or publishes a pending owner with a quota and optional seed. -/
namespace Vive.Core.Reference.Library.Collection.Producer
structure Prepared where
  ok : Bool
  owner : Value
  left : UInt64
  mem : Memory
structure Opening where
  owner : Value
  seed : Value
  target : UInt64
  policy : RunPolicy
  mem : Memory
  units : Nat
  reply : Prepared

namespace Opening
def role (seeded : Bool) (owner seed : Value) (left : UInt64) :=
  if seeded then Value.record [owner,seed,.word left] else .record [owner,.word left]
def before (r : Opening) (seeded : Bool) : Slots :=
  if seeded then #[some r.owner,word r.target,some r.seed,none,none]
  else #[some r.owner,word r.target,none,none]
def pending (r : Opening) (seeded : Bool) (owner : Value) (left : UInt64) : Slots :=
  let edit := some (role seeded owner r.seed left)
  if seeded then #[none,word r.target,none,edit,word left] else #[none,word r.target,edit,word left]
def after (r : Opening) (seeded : Bool) :=
  if r.reply.ok then r.pending seeded r.reply.owner r.reply.left else r.before seeded
def call (r : Opening) (seeded : Bool) : Adapter.Call :=
  ⟨r.before seeded,r.mem,r.policy,r.units,r.reply.ok,r.after seeded,r.reply.mem⟩
def spec (opening : I → Opening) (seeded : Bool) (r : I) := (opening r).call seeded
end Opening
end Vive.Core.Reference.Library.Collection.Producer
