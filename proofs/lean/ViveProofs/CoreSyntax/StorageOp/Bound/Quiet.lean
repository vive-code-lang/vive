-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Early.Checked

/-! These rows need neither provider redirection nor an
    exclusive slice wrapper when the worker owns no child. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bound
open Vive.Core

structure Quiet (body : Array Line) : Prop where
  joined : body.any (fun l => l.words.head? == some "parallel dispatch") = false
  limbs : ∀ ln ∈ body, Early.Inert ln

private theorem idle_list {f : α → Result α} (xs : List α) (h : ∀ x ∈ xs, f x = .ok x) : xs.mapM f = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons,h x (.head _),ih (fun _ m => h _ (.tail _ m))]
    rfl

theorem idle_rows {f : Line → Result Line} {rows out : Array Line}
    (run : rows.mapM f = .ok out) (same : ∀ ln ∈ rows, f ln = .ok ln) : out = rows := by
  have e := Array.toList_mapM (f := f) (xs := rows)
  rw [run,idle_list _ (fun _ m => same _ (Array.mem_toList.mp m))] at e
  have h : out.toList = rows.toList := Except.ok.inj e
  exact Array.toList_inj.mp h

end ViveProofs.CoreSyntax.StorageOp.Bound
