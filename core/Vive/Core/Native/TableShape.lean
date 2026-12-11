-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Literal

/-! Table storage shared by linked workers. -/
namespace Vive.Core.Native

/-- A reader can survive edits to the entries. Its bounds check and address
    calculation depend on the shape, which is part of the link name. -/
structure TableShape where
  width : WordWidth
  count : Nat

def TableShape.ofTable (t : WordTable) : TableShape := ⟨t.width, t.words.size⟩

def TableShape.symbol (t : TableShape) (name : String) :=
  s!"vv_data_{t.width.bits}_{t.count}_{name}"

/-- The provider owns the prefix of computed results. When complete,
    every remaining ordinal produces ordinary refusal. -/
structure RowImage where
  width? : Option WordWidth := none
  count : Nat
  complete : Bool := false
  internal : Bool := false
  deriving Inhabited

def RowImage.symbol (image : RowImage) (name : String) :=
  match image.width? with
  | none => s!"vv_rows_{image.count}_{name}"
  | some width => s!"vv_words_{width.bits}_{image.count}_{name}"

/-- Substitutions selected by the linker for this translation unit. -/
structure TableReads where
  literal? : String → Option TableShape := fun _ => none
  image? : String → Option RowImage := fun _ => none

end Vive.Core.Native
