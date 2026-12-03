-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Locals.Path

namespace Vive.Core.Native.ObjectC.Locals
open Reference.ObjectCodec (aligned parts composite)
open C.Objects.Locals (Piece)
open Machine (Scope)

abbrev Field := (ObjectShape × Nat) × Nat
def piece : Field → Piece
  | ((t,off),slot) => ⟨slot,off,t.layout.size,stage t⟩

def format (ctx : Scope) (width : Nat) : Field → Prop
  | ((t,off),slot) => ctx.kind slot = target t ∧ off+t.layout.size ≤ width
instance : Decidable (format ctx width f) := by obtain ⟨⟨_,_⟩,_⟩ := f; unfold format; infer_instance

def Spec (ctx : Scope) (s : ObjectShape) (dst : Nat) (xs : List Nat) (width : Nat) (ps : List Piece) :=
  composite s ∧ aligned s ∧ dst < ctx.vars.length ∧ width = s.layout.size ∧
    (parts s).length = xs.length ∧ ((parts s).zip xs).map piece = ps ∧ ps.Pairwise Piece.apart ∧
    ∀ f ∈ (parts s).zip xs, format ctx width f
instance : Decidable (Spec ctx s d xs width ps) := by unfold Spec; infer_instance

structure Construction (ctx : Scope) (d : Nat) (xs : List Nat) (width : Nat) (ps : List Piece) where
  shape : ObjectShape
  result : ctx.kind d = .object shape
  form : Spec ctx shape d xs width ps

def construct (ctx : Scope) (d : Nat) (xs : List Nat) (width : Nat) (ps : List Piece) : Option (Construction ctx d xs width ps) :=
  match h : ctx.kind d with
  | .object s => if ok : Spec ctx s d xs width ps then some ⟨s,h,ok⟩ else none
  | _ => none

def plain : PlacePath := ⟨false,[]⟩

end Vive.Core.Native.ObjectC.Locals
