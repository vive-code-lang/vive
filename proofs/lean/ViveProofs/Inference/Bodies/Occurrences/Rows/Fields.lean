-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Labels
import ViveProofs.Inference.Bodies.Occurrences.Rows.Bindings

/-! The source order of formal labels and the ground
    types of their corresponding cells determine both
    the binding sites and the published input vector. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

private theorem zip {fs : List Formal} (σ) :
    (fs.map Prod.fst).zip (fs.map (fun p => σ p.2.1)) = slots fs σ := by
  induction fs with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,List.zip_cons_cons,ih]; rfl

theorem names (h : Labeled w sig) (σ) : fields w (contract σ sig) = slots sig.params.toList σ := by
  unfold fields contract
  rw [←h]
  exact zip σ

theorem arguments (h : Labeled w sig) (σ) : params (fields w (contract σ sig)) = Finalization.params sig σ := by
  rw [names h]
  simp [params,slots,Finalization.params,Function.comp_def,←Array.toList_map]

theorem at_snapshot {q : Problem} {w : Work} (sig : Signature) (seen : q.signatures[w.decl.name.text]? = some sig)
    (ps : Labeled w sig) {p : Receipt} (wrote : marks z σ = p.write (seeded (slots sig.params.toList σ))) :
    emitted q (w.snapshot z) σ = report w (contract σ sig) p := by
  unfold emitted Finalization.chart report
  have lookup_ : Persistence.signature q (w.snapshot z).work = sig := signature_of seen
  rw [lookup_]
  dsimp only
  rw [arguments ps,names ps,←wrote]
  rfl

end ViveProofs.Inference.Bodies.Occurrences.Rows
