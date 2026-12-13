-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Storage
import Vive.Core.Reference.Library.Adapter.Structure

/-! Read the occupied count and capacity through a symbolic sparse
    owner or a shared reference to its storage. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

open Adapter
namespace Image
variable {I W V : Type}
structure Metrics (env : World I W V) (key : V) (α : Type := UInt64) [Resident α] where
  image : I → Image α
  length : Number W
  capacity : Number W
  stored : ∀ x, (env x).object key = (image x).storage
  len : ∀ x, (env x).number length = (image x).count.toUInt64
  cap : ∀ x, (env x).number capacity = (image x).cap.toUInt64

def located (f : Structured W V) (i : Nat) (k : V) :=
  f.object? i = some (.atom k) ∨ f.object? i = some (.ref (.atom k))

instance [DecidableEq W] [DecidableEq V] (f : Structured W V) (i : Nat) (k : V) :
    Decidable (located f i k) := inferInstanceAs (Decidable (_ ∨ _))

namespace Metrics
variable {env : World I W V} {key : V} {f : Structured W V}

theorem holds (r : Metrics env key α) (x : I) (h : located f i key) :
    Holds ((env x).structured.slots f) i (r.image x) := by
  cases h with
  | inl a => left; rw [←r.stored x]; exact (env x).structured.held a
  | inr a => right; rw [←r.stored x]; exact (env x).structured.held a

def effect? [DecidableEq W] [DecidableEq V] (r : Metrics env key α) (op : Op) (f : Structured W V) (m : Nat) :
    Option (Adapter.Effect env.structured op f m) :=
  match op with
  | .slen j i =>
    if h : located f i key then
      some ⟨true,f.set! j (.word r.length),m,fun x => by
        simp only [World.structured,(r.holds x h).length,Env.put,←r.len x]; rfl⟩ else none
  | .scap j i =>
    if h : located f i key then
      some ⟨true,f.set! j (.word r.capacity),m,fun x => by
        simp only [World.structured,(r.holds x h).capacity,Env.put,←r.cap x]; rfl⟩ else none
  | _ => none
end Metrics
end Image

end Vive.Core.Reference.Library.WordDeque
