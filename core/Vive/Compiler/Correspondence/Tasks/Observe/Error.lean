-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Codec
import Vive.Compiler.ValueABI.Layout
import Vive.Compiler.Correspondence.Tasks.Prefix.Source

namespace Vive.Compiler.Correspondence.Tasks.Observe
open Core Reference

/-- The launch-error alternative of the parent Result has tag one
    and integer payload zero. Compute its canonical representation
    independently, including any padding for a wider success type. -/
def launchError := ValueABI.Datum.variant 1 (.integer 0)

structure ErrorABI (source : Expression.Source) where
  success : Surface.Ty
  failure : Surface.Ty
  result : source.fn.result = .result success failure
  shape : ValueABI.Shape
  describes : ValueABI.Describes source.types source.fn.result shape
  words : List UInt64
  encoded : ValueABI.Encoding shape launchError words

def errorABI (source : Expression.Source) : Result (ErrorABI source) := do
  let form ← ValueABI.reader source.types source.fn.result
  match eq : source.fn.result with
  | .result success failure =>
    match enc : form.val.encode? launchError with
    | some words => return ⟨success,failure,eq,form.val,form.property,words,ValueABI.Shape.encode_sound enc⟩
    | none => throw "Err(0) outside the parent result domain"
  | _ => throw "expected a Result-returning task parent"

def Published (slots : Slots) (ports : List Nat) (words : List UInt64) :=
  ports.map (fun i => slots[i]?) = words.map (fun v => some (Library.word v))

def read (slots : Slots) (ports : List Nat) :=
  ports.map fun i => match slots[i]?.join with | some (.word w) => w | _ => 0

theorem Published.words (h : Published slots ports encoded) : read slots ports = encoded := by
  induction ports generalizing encoded with
  | nil => cases encoded <;> first | rfl | cases h
  | cons i is ih =>
    cases encoded with
    | nil => cases h
    | cons x xs =>
      obtain ⟨head,tail⟩ := List.cons.inj h
      have rest := ih tail
      simp only [read,List.map_cons] at rest ⊢
      change slots[i]? = some (Library.word x) at head
      rw [rest,head]
      rfl

theorem ErrorABI.decodes (abi : ErrorABI source) (h : Published slots ports abi.words) :
    abi.shape.decode? (read slots ports) = some launchError := by
  rw [h.words]
  exact (abi.shape.decode_iff abi.describes.valid).mpr abi.encoded

end Vive.Compiler.Correspondence.Tasks.Observe
