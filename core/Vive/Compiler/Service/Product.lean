-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Attach
import Vive.Compiler.Service.Compare
import Vive.Compiler.Reference
import Vive.Compiler.Native

/-!
# The issued service and its report

The native wrapper and the public reference runner select the service
ABI from the original declarations. Keep the returned lowering and
the translation unit constructed from it. The comparison uses the
stock interpreter to observe the exact prepared graph.
-/
namespace Vive.Compiler.Service
open Vive.Core
open Vive.Runtime.Service (RunOptions)
variable {p : Checked} {trusted : List String} {opts : Optimizer.Options}

theorem preparation (made : prepare graph trusted opts name = .ok s) :
    Vive.Compiler.Service.entry graph name = .ok (s.root,s.grants) ∧
    Native.Lowering.prepare graph name "vv_" true (options := opts) (reportBanks := true) = .ok s.lowering := by
  unfold prepare at made
  obtain ⟨⟨q,g⟩,found,made⟩ := Result.bind_ok made
  obtain ⟨_,_,made⟩ := Result.bind_ok made
  obtain ⟨l,issued,made⟩ := Result.bind_ok made
  cases made
  exact ⟨found,issued⟩

structure Product (p : Checked) (trusted : List String) (opts : Optimizer.Options) where
  visible : ∃ q, p.entry "main" = .ok q
  graph : Checked
  reached : p.reachable "main" = .ok graph
  workers : Prepared
  issued : prepare graph trusted opts = .ok workers
  unit : Vive.C.TranslationUnit
  emitted : workers.render = .ok unit
  launches : Launch.Profiles {} (reports graph workers.lowering.graph) []
  reports : Same graph workers.lowering.graph

def product (p : Checked) (trusted : List String := []) (options : Optimizer.Options := {}) : Result (Product p trusted options) := do
  let q ← Result.attach (p.entry "main")
  let g ← Result.attach (p.reachable "main")
  let s ← Result.attach (prepare g.val trusted options)
  let unit ← Result.attach s.val.render
  let profiles := samples g.val s.val.lowering.graph
  let same ← (assess profiles).mapError Difference.message
  return ⟨⟨q.val,q.property⟩,g.val,g.property,s.val,s.property,unit.val,unit.property,profiles,same.down⟩

variable (c : Product p trusted opts)

theorem Product.lowering : Native.Lowering.prepare c.graph "main" "vv_" true (options := opts) (reportBanks := true) = .ok c.workers.lowering :=
  (preparation c.issued).2

theorem Product.executable (selected : observe || Vive.Compiler.Service.selected p) :
    Vive.Compiler.executable p observe policy trusted opts = .ok c.unit := by
  obtain ⟨_,hit⟩ := c.visible
  simp [Vive.Compiler.executable,discard,hit,selected,c.reached,Vive.Compiler.Service.executable,c.issued,c.emitted,bind,Except.bind,pure,Except.pure]
  rfl

/-- File aliases affect entry selection only. The chosen graph and worker
    execute with the same service options as a direct launch. -/
theorem reference_selected {names : String → Option String} (selected : flags? p args resolve = some flags)
    (picked : resolve "main" = .ok name) (reached : p.reachable name = .ok graph) :
    Vive.Compiler.reference p args resolve names = (RunOptions.parse {} flags >>= fun cfg => run graph cfg name) := by
  simp only [Vive.Compiler.reference,selected,picked,reached,bind,Except.bind]

theorem Product.reference (selected : Vive.Compiler.Service.flags? p args = some flags) :
    Vive.Compiler.reference p args = (RunOptions.parse {} flags >>= fun cfg => run c.workers.lowering.graph cfg) := by
  rw [reference_selected selected rfl c.reached]
  exact congrArg (fun f => RunOptions.parse {} flags >>= f) (funext c.reports)

theorem Product.interpreted (same : Same original c.graph) : Same original c.workers.lowering.graph :=
  fun cfg => (same cfg).trans (c.reports cfg)

theorem Product.source_reference (same : Same original c.graph) (selected : flags? p args = some flags) :
    Vive.Compiler.reference p args = (RunOptions.parse {} flags >>= fun cfg => run original cfg) := by
  rw [c.reference selected]
  exact congrArg (Bind.bind (RunOptions.parse {} flags)) (funext (fun cfg => (c.interpreted same cfg).symm))

end Vive.Compiler.Service
