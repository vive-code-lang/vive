-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Syntax
import ViveProofs.Scheduling.Scope.Windows.Order

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Concurrency

private theorem sequence_idle {paths : List Paths} (none : ∀ p ∈ paths, p = idle) : sequence paths = idle := by
  induction paths with
  | nil => rfl
  | cons x xs ih => rw [sequence,none _ (.head _),ih (fun x h => none _ (.tail _ h)),before_idle]

private theorem focused (parse : Parsed group raw s) (mutable : (partition? s).isSome)
    (worker : w ∈ s.workers) : ∃ window, Windows.Capture w window := by
  obtain ⟨_,used⟩ := Option.isSome_iff_exists.mp mutable
  obtain ⟨captured,_⟩ := (Windows.parsed_partition ((scope_iff (path := "")).mpr parse)).mp used
  obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp (Array.mem_toList_iff.mpr worker)
  obtain ⟨_,_,one⟩ := captured.origin idx
  exact ⟨_,one⟩

private def isWindow (e : Expr) := e matches .window ..

private theorem window_idle (shape : Windows.Capture worker range_) (call : worker.call = .call target args)
    (h : arg ∈ args) (window : isWindow arg) : ofExpr arg = idle := by
  cases shape with
  | call hit sole lower =>
    cases hit.symm.trans call
    have member : arg ∈ args.filter isWindow := Array.mem_filter.mpr ⟨h,window⟩
    change args.filter isWindow = _ at sole
    rw [sole] at member
    simp at member
    subst arg
    cases lower <;> simp [ofExpr]

/-- Worker actuals in the launch prefix are snapshots. A window
    names its root and endpoint bindings, so taking the snapshots
    cannot consume any of the new observations. -/
theorem worker_idle (p : Parsed group raw s) (member : w ∈ s.workers) : ofExpr w.call = idle := by
  have direct := p.operands w member
  cases call : w.call <;> simp [Direct,call] at direct
  rename_i target args
  rw [call_paths]
  apply sequence_idle
  rintro _ h
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp h
  have shape := direct e (Array.mem_toList_iff.mp mem)
  cases e <;> simp only [Scope.Capture] at shape <;> try contradiction
  case window =>
    obtain ⟨range_,ok⟩ := focused p shape member
    exact window_idle ok call (Array.mem_toList_iff.mp mem) rfl
  all_goals simp [ofExpr]

end ViveProofs.Scheduling.Scope.Usage
