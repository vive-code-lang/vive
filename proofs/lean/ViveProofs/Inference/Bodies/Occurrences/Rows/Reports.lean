-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Models
import ViveProofs.Inference.Bodies.Finalization.Result

/-! The possible source reports of each declaration are
    exactly the reports obtained by reading its inferred
    row in all models of the shared closure. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Surface.Rewrite (Paired)
open Headers (Schema specification)

abbrev Faithful (s : Schema) (ws : Array Work) := (ordinary s ws).Faithful

theorem Models.faithful (worlds : Models s ws rs q) (adm : Declarations.Admissible s ws) : Paired (Faithful s ws q) ws rs :=
  Rules.Models.faithful worlds (fun h m x y => single adm h m x y)

theorem reports (form : Checking.Plain (specification work env ts) work r) (run : Setup.Computes work env ext ts rows out) :
    Paired (Faithful (specification work env ts) work out) work rows :=
  (models form run).faithful (Checking.produced form run).evidence.valid

theorem Faithful.model (h : Faithful s ws q w row) (m : Model q.store σ) : Possible s ws w (emitted q row σ) :=
  (h.choices _).mpr ⟨σ,m,rfl⟩

end ViveProofs.Inference.Bodies.Occurrences.Rows
