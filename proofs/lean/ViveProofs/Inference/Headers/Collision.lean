-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Decide

/-! A valid prefix followed by an already registered name produces
    the duplicate diagnostic at that new declaration's exact site,
    independently of the following headers. -/
namespace ViveProofs.Inference.Headers
open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open Traversal (sequence)

private theorem submitted_names (read : Reads (sequence registerWork xs) q () z) (n : String) :
    n ∈ z.signatures ↔ n ∈ q.signatures ∨ n ∈ xs.map workKey := by
  induction xs generalizing q with
  | nil => cases read; simp
  | cons w xs ih =>
    obtain ⟨_,_,run,ok⟩ := (reads_bind ..).mp read
    obtain ⟨f,put⟩ := register_insert run
    rw [ih ok,put,Std.HashMap.mem_insert]
    simp only [beq_iff_eq,List.map_cons,List.mem_cons,workKey]
    simp only [eq_comm,or_comm,or_left_comm,or_assoc]

private theorem ready {xs : List Work} (h : LegalHeaders xs.toArray env ext) :
    ∃ z, Reads (sequence registerWork xs) (start env ext ts) () z := by
  have sel := register_iff (q := start env ext ts) (blank empty_frame rfl) xs.toArray
  have fresh : Available (start env ext ts) xs.toArray.toList := by simp [Available,Unclaimed,start]
  obtain ⟨_,_,read⟩ := sel.mpr ⟨fresh,h⟩
  rw [register_series] at read
  obtain ⟨_, _, eq, read⟩ := (reads_bind ..).mp read
  cases eq
  obtain ⟨_, z, read, _⟩ := (reads_bind ..).mp read
  exact ⟨z,read⟩

private theorem append (xs ys : List Work) : sequence registerWork (xs ++ ys) =
    (sequence registerWork xs >>= fun _ => sequence registerWork ys) := by
  induction xs with
  | nil => simp [sequence]
  | cons x xs ih => simp [sequence,ih,bind_assoc]

private theorem after {op : Solve α} {k : α → Solve β} (read : Reads op q x z) :
    Pass.finish (op >>= k) q = Pass.finish (k x) z := by
  change op q = .ok x z at read
  simp [Pass.finish,Bind.bind,EStateM.bind,read]

private theorem stop {op : Solve α} {k : α → Solve β} (h : Pass.finish op q = .error msg) :
    Pass.finish (op >>= k) q = .error msg := by
  cases r : op q <;> simp [Pass.finish,Bind.bind,EStateM.bind,r] at h ⊢
  exact h

theorem first_duplicate {xs : List Work} (before : LegalHeaders xs.toArray env ext) (conflict : workKey w ∈ xs.map workKey) :
    prepare (xs ++ w :: after_).toArray env ext ts = failAt w.path w.decl.name.toSite "S_DUPLICATE" "duplicate callable declaration" := by
  obtain ⟨z,seen⟩ := ready (ts := ts) before
  have hit := duplicate (w := w) ((submitted_names seen _).mpr (.inr conflict))
  let q := start env ext ts
  have failed : Pass.finish (registerSignatures (xs ++ w :: after_).toArray) q =
      failAt w.path w.decl.name.toSite "S_DUPLICATE" "duplicate callable declaration" := by
    rw [register_series]
    change Pass.finish (sequence registerWork (xs ++ w :: after_) >>= fun _ => sequence registerItem q.env.signatures.toList) q = _
    rw [append,bind_assoc,after seen,sequence,bind_assoc]
    exact stop hit
  change (Pass.finish (registerSignatures (xs ++ w :: after_).toArray) q >>= fun p => pure (BodyChecker.mk p.2)) = _
  rw [failed]
  rfl

end ViveProofs.Inference.Headers
