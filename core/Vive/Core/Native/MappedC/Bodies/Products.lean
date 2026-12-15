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

def after (name : Ty) (r : Row) (m : ProductMove) :=
  if m.pack then emit (retire r m.fields) m.object (.product name)
  else fill (erase r m.object) m.fields

def Ready (s : Schema) (w : Context) (r : Row) (name : Ty) (m : ProductMove) :=
  m.first = 0 ∧ s.arity name = some m.fields.length ∧ w.valid m.object (.product name) ∧
    if m.pack then ∀ i ∈ m.fields, (i,.word) ∈ r
    else (m.object,.product name) ∈ r ∧ ∀ i ∈ m.fields, w.valid i .word

instance : Decidable (Ready s w r name m) := by unfold Ready; infer_instance

def injected (s : Schema) (r : Row) (dst : Nat) (ty : Ty) (tag : Nat) (ids : List Nat) :=
  emit (retire r ids) dst (.product ty) ++
    (List.range (s.tags ty)).filterMap (fun i => if i = tag then none else some (dst,.excluded i))

def Certain (s : Schema) (r : Row) (ty : Ty) (src tag : Nat) :=
  ∀ j ∈ List.range (s.tags ty), j ≠ tag → (src,.excluded j) ∈ r

def Opens (s : Schema) (w : Context) (r : Row) (ty : Ty) (src tag first : Nat) (ids : List Nat)
    (yes no : Nat) (block : Vive.C.Mapped.Body.Block) :=
  (src,.product ty) ∈ r ∧ s.arm? ty tag = some (first,ids.length) ∧
    ((block = .jump (C.label no) ∧ (src,.excluded tag) ∈ r ∧ w.next no r) ∨
  (∀ i ∈ ids, w.valid i .word) ∧ w.next yes (fill (erase r src) ids) ∧
    ((block = .extract src first ids (C.label yes) (some (tag,C.label no)) ∧ w.next no ((src,.excluded tag)::r)) ∨
     ((block = .extract src first ids (C.label yes) none ∨ (ids = [] ∧ block = .jump (C.label yes))) ∧
       Certain s r ty src tag)))

instance : Decidable (Opens s w r ty src tag first ids yes no block) := by unfold Opens Certain; infer_instance

end Products
end Vive.Core.Native.MappedC.Bodies
