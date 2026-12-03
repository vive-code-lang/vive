-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Accept
import ViveProofs.Inference.Headers.Legal

/-! A header can allocate its signature exactly when its parameter
    names are distinct and its mode, origin and return conditions
    hold. The result is independent of the incoming solver state. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

open ViveProofs.Parser (Reads)

private def freshNames (seen : Std.HashSet String) (ps : List ParamDecl) :=
  (ps.map (·.name.text)).Nodup ∧ ∀ p ∈ ps, p.name.text ∉ seen

private theorem freshNames_cons (seen : Std.HashSet String) (p : ParamDecl) (ps : List ParamDecl) :
    freshNames seen (p :: ps) ↔ p.name.text ∉ seen ∧ freshNames (seen.insert p.name.text) ps := by
  simp only [freshNames, List.map_cons, List.nodup_cons, List.forall_mem_cons,
    Std.HashSet.mem_insert, beq_iff_eq, not_or]
  constructor
  · rintro ⟨⟨diff, distinct⟩, new, remaining⟩
    exact ⟨new, distinct, fun y h => ⟨fun eq => diff (List.mem_map.mpr ⟨y, h, eq.symm⟩), remaining y h⟩⟩
  · rintro ⟨new, distinct, next⟩
    refine ⟨⟨?_, distinct⟩, new, fun y h => (next y h).2⟩
    intro hit
    obtain ⟨y, h, eq⟩ := List.mem_map.mp hit
    exact (next y h).1 eq.symm

private def Checks (w : Work) (env : TypeEnv) (native : Bool) (seen : Std.HashSet String) (ps : List ParamDecl) :=
  freshNames seen ps ∧ ∀ p ∈ ps, ParameterOK w env native p

private theorem checks_cons :
    Checks w env native seen (p :: ps) ↔ (p.name.text ∉ seen ∧ ParameterOK w env native p) ∧
      Checks w env native (seen.insert p.name.text) ps := by
  simp only [Checks, freshNames_cons, List.forall_mem_cons, and_left_comm, and_assoc]

private theorem params_iff (w : Work) (env : TypeEnv) (native : Bool) (ps : List ParamDecl) (acc) (q : Problem) :
    Can (ps.foldlM (w.addParameter env native) acc) q ↔ Checks w env native acc.2 ps := by
  induction ps generalizing acc q with
  | nil => simp [Checks, freshNames, can_pure]
  | cons p ps ih =>
    rw [checks_cons, List.foldlM_cons, can_then (target := Checks w env native (acc.2.insert p.name.text) ps) _ _ _ ?_,
      addParameter_iff]
    intro next z step
    obtain ⟨_, _, _, names, _⟩ := addParameter_ok step
    rw [ih, names]

theorem formals_iff (w : Work) (q : Problem) : Can (Elaboration.formals w) q ↔ Legal q.env q.externalNames w := by
  unfold Elaboration.formals
  rw [can_get]
  dsimp only
  rw [can_then (target := ResultOK q.env w) _ _ _ ?_]
  · change (Can (w.function.params.foldlM (w.addParameter q.env (nativeProvider q.externalNames w)) (#[], {})) q ∧ _) ↔ _
    rw [← Array.foldlM_toList, params_iff]
    simp [Checks, freshNames, Legal, and_assoc]
  · rintro ⟨params, seen⟩ z _
    dsimp only
    rw [can_final _ _ _ (by intro _ _; rw [can_return]; exact can_fresh ..), can_lift, result_iff]

theorem imported_can (f : FunctionType) (q : Problem) : Can (importedFormals f) q := by
  unfold importedFormals
  rw [can_final _ _ _ (by intro _ _; rw [can_return]; exact can_fresh ..)]
  apply Can.each
  rintro ⟨⟨name, ty⟩, i⟩ q
  dsimp only
  rw [can_return]
  exact can_fresh ..

theorem import_can (name : String) (f : FunctionType) (q : Problem) : Can (registerImport name f) q := by
  unfold registerImport
  rw [can_get]
  split
  · exact can_pure ..
  · rw [can_final _ _ _ (by intro _ _; exact can_modify ..)]
    exact imported_can ..

theorem registerWork_iff (w : Work) (q : Problem) : Can (registerWork w) q ↔ Legal q.env q.externalNames w := by
  unfold registerWork
  change Can (Elaboration.formals w >>= fun sig =>
    modify fun s => {s with signatures := s.signatures.insert w.decl.name.text sig}) {q with path := w.path} ↔ _
  rw [can_final _ _ _ (by intro _ _; exact can_modify ..), formals_iff]

end ViveProofs.Inference.Headers
