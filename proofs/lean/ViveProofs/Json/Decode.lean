-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Json.Object

/-! Typed fields of the JSON headers transported by the compiler. -/
namespace ViveProofs.Json
open Lean (fromJson? toJson)

theorem decoded {α : Type} [Lean.FromJson α] (hit : field? j k = some v) :
    j.getObjValAs? α k = fromJson? v := by
  unfold Lean.Json.getObjValAs? Lean.Json.getObjValD
  rw [show (j.getObjVal? k).toOption = some v from hit]; rfl

private theorem array {α : Type} (write : α → Lean.Json) (read : Lean.Json → Except String α)
    (item : ∀ x, read (write x) = .ok x) (xs : Array α) : (xs.map write).mapM read = .ok xs := by
  have lists (ys : List α) : (ys.map write).mapM read = .ok ys := by
    induction ys <;> simp_all [bind,Except.bind,pure,Except.pure]
  rw [Array.mapM_eq_mapM_toList,Array.toList_map,lists]
  rfl

theorem strings (xs : Array String) : fromJson? (toJson xs) = .ok xs :=
  array Lean.Json.str Lean.Json.getStr? (fun _ => rfl) xs

theorem documents (xs : Array Lean.Json) : fromJson? (toJson xs) = .ok xs :=
  array id Except.ok (fun _ => rfl) xs

end ViveProofs.Json
