-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Context

/-! The record cell becomes live when packed from its ordered word
fields. Unpacking transfers those fields into the destination cells.
The consumed slots drop out of the successor facts. -/
namespace Vive.Core.Native.MappedC.Bodies
open Vive.C.Mapped.Body (ProductMove)
namespace Products

def source (move_ : ProductMove) : Op :=
  if move_.pack then .pack move_.object move_.fields else .unpack move_.object move_.fields

def retire (r : Row) (fields : List Nat) := fields.foldl erase r

def fill (r : Row) (fields : List Nat) := fields.foldl (fun next i => emit next i .word) r

def after (name : String) (r : Row) (m : ProductMove) :=
  if m.pack then emit (retire r m.fields) m.object (.product name)
  else fill (erase r m.object) m.fields

def Ready (s : Schema) (w : Context) (r : Row) (name : String) (m : ProductMove) :=
  m.first = 0 ∧ s.arity name = some m.fields.length ∧ w.valid m.object (.product name) ∧
    if m.pack then ∀ i ∈ m.fields, (i,.word) ∈ r
    else (m.object,.product name) ∈ r ∧ ∀ i ∈ m.fields, w.valid i .word

instance : Decidable (Ready s w r name m) := by unfold Ready; infer_instance

end Products
end Vive.Core.Native.MappedC.Bodies
