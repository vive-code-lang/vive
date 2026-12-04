-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Foreign.Handler
import Vive.C.Scalar.Foreign.Service

/-! A typed C provider receives the actual descriptor data and
    length, scalar inputs and vacant output stages. Its answer
    carries the observed heap after the call. A copy arm requires
    its designated word stage to have been initialized. -/
namespace Vive.C.Views.Foreign

structure Input where
  args : Slots
  heap : Heap

structure Output where
  words : Scalar.Foreign.Reply
  heap : Heap

def normalize : Value → Value
  | .view d => if d.len == 0 then .view ⟨none,0⟩ else .view d
  | v => v

def canonical (i : Input) := {i with args := i.args.map (Option.map normalize)}

abbrev Service (σ : Type) := Scalar.Foreign.Service σ Input Output
abbrev Host (σ : Type) := Scalar.Foreign.Host σ Input Output

def Handler.ready (h : Handler) (s : Slots) :=
  ∀ i ∈ h.body.operands.filterMap id, s[i]?.join.isSome

instance : Decidable (Handler.ready h s) := by unfold Handler.ready; infer_instance

def Handler.inputs (h : Handler) (s : Slots) (heap : Heap) : Input :=
  ⟨(h.body.operands.map fun r => r.bind (fun j => s[j]?.join)).toArray,heap⟩

def Handler.valid (h : Handler) (reply : Scalar.Foreign.Reply) :=
  ∀ pair ∈ h.body.writes reply.ok, (reply.get pair.2).isSome

instance : Decidable (Handler.valid h reply) := by unfold Handler.valid; infer_instance

def Handler.updated (h : Handler) (s : Slots) (reply : Scalar.Foreign.Reply) : Slots :=
  Array.ofFn (n := h.params.length) fun i =>
    match (h.body.writes reply.ok).lookup i.val with
    | some j => (reply.get j).map Value.word
    | none => s[i.val]!

end Vive.C.Views.Foreign
