-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.FixedRows

/-! The selected constructor, validator, row push, projection and
    flattening workers implement a table containing exactly the
    accepted rows, in supplied order. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace FixedRows
open Reference.Library.Collection.Fixed
variable (lib : Inventory files) (w t : Ty)
structure Family where
  init : Worker lib "row_vector_with_capacity" [w,t] Catalog.FixedRows.start
  arrange : Worker lib "fixed_array" [w,t] Catalog.FixedRows.wrapped
  push : Worker lib "row_vector_push" [w,t] Catalog.FixedRows.push
  length : Worker lib "row_vector_len" [w,t] Catalog.FixedRows.length
  part : Worker lib "row_vector_row" [w,t] Catalog.FixedRows.atIndex
  take : Worker lib "vector_into_flattened" [w,t] Catalog.FixedRows.transfer
def certify : Result (Family lib w t) := do
  let make name rule := Worker.read lib name [w,t] rule
  return ⟨← make _ _,← make _ _,← make _ _,← make _ _,← make _ _,← make _ _⟩
variable {lib w t} (f : Family lib w t) (s : Session n)
def Runs (f : Family lib w t) : (s : Session n) → List (Item n) → Prop
  | _,[] => True
  | s,x::xs => f.arrange.runs (arrange (s.box x)) ∧ f.push.runs (Push.spec (s.request x)) ∧ Runs f (s.next x) xs
theorem run (xs : List (Item n)) : Runs f s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons x xs ih => exact ⟨f.arrange.executes _,f.push.executes _,ih _⟩
def flattenOut (s : Session n) (rows : Rows) := s.asSource.call #[some s.table.value,none] true
  #[none,some (.buffer s.table.cells.cap rows.flatten.toArray)]
structure Result_ (f : Family lib w t) (s : Session n) (rows : Rows) : Prop where
  length_ : s.table.count.toNat=rows.length
  measure : f.length.runs (count s.asSource)
  returns_ : ∀ i, f.part.runs (row (s.query i))
  contents : ∀ i : UInt64, (s.table.part i).map unview=rows[i.toNat]?
  flatten : f.take.runs (flattenOut s rows)
theorem result (r : Represents s.table rows) : Result_ f s rows := by
  have flat := f.take.executes s.asSource
  change f.take.runs (flatten s.asSource) at flat
  have data : rows.flatten.toArray=s.table.cells.items := by rw [←r.contents]
  refine ⟨r.count,f.length.executes _,fun _ => f.part.executes _,fun i => r.row i,?_⟩
  rw [flattenOut,data]
  exact flat
theorem Family.session (f : Family lib w t) (c : Start) (ok : c.spec.ok) (xs : List (Item c.size)) :
    let state := c.session ok
    f.init.runs c.spec ∧ Runs f state xs ∧ Result_ f (state.final xs) (state.accepted xs) := by
  let s := c.session ok
  have v := (s.final xs).rep
  rw [Session.contents,show s.rows=[] from rfl,List.nil_append] at v
  exact ⟨f.init.executes _,run f s xs,result f _ v⟩
end FixedRows

end ViveProofs.Libraries.Authored
