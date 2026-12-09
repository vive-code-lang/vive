-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Rows

/-! Source order and original paths in a linked inventory of
    headers, including the application of a path-aware reader. -/
namespace ViveProofs.CoreSyntax.Linked.HeaderRows
open Vive.Core (Result)
variable {Row : Type}
open Vive.Source (Module)
open Vive.Frontend (Inputs parseModule)

def input (get : Inputs → List Row) (files : List Inputs) :=
  files.flatMap fun f => (get f).map (f.path,·)

def source (get : Module → List Row) (ms : List Module) :=
  ms.flatMap fun m => (get m).map (m.file.getD "",·)

theorem parsed (get : Inputs → List Row) (lines : Module → List Row)
    (eq : ∀ {m f}, parseModule m = .ok f → get f = lines m)
    (h : ms.mapM parseModule = .ok files) : input get files = source lines ms := by
  have all := (Types.each_iff _).mp h
  clear h
  unfold input source
  induction all with
  | nil => rfl
  | cons parse _ ih => simp only [List.flatMap_cons,eq parse,(inventory parse).1,ih]

theorem retained (lines : Module → List Row)
    (same : ∀ {m n}, Layouts.SameUnit m n → lines n = lines m)
    (h : Layouts.Retains ms ns) : source lines ns = source lines ms := by
  unfold source
  induction h with
  | nil => rfl
  | cons first _ ih => simp only [List.flatMap_cons,same first,first.file,ih]

private theorem segment (read : String → Row → Result α) (path : String) (xs : List Row) :
    (xs.map (path,·)).mapM (fun row => read row.1 row.2) = xs.mapM (read path) := by
  induction xs <;> simp [List.mapM_cons, *]

theorem flat (get : Inputs → List Row) (read : String → Row → Result α) (files : List Inputs) :
    (files.flatMapM fun f => (get f).mapM (read f.path)) =
      (input get files).mapM fun row => read row.1 row.2 := by
  unfold input
  induction files with
  | nil => rfl
  | cons file tail ih =>
    simp only [List.flatMapM_cons,List.flatMap_cons,List.mapM_append,segment,ih]

end ViveProofs.CoreSyntax.Linked.HeaderRows
