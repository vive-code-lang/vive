-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Fields
import ViveProofs.Optimization.BitDemand.Correctness

/-! Both ways to validate a worker group preserve exactly the public
    result of the raw graph at each instruction budget. -/
namespace ViveProofs.Renderer.Views.Group
open Vive.Core Reference Native.ViewC.Group
open Vive.Compiler.Optimization (observed)
open ViveProofs.Optimization.BitDemand (exec)
variable {p : Checked} {root : String} (cfg : Fields p root) {q : CheckedProc}

theorem demanded (mem : q ∈ p.procs) (site : q.code[pc]? = some (.step (.byteLoad dst src i l) y n)) :
    ∃ mask, BitDemand.Flow.fits l mask (cfg.read q.decl.name pc l) := by
  cases cfg with
  | entire => exact ⟨0,by simp [Fields.read,BitDemand.Flow.whole,BitDemand.Flow.fits,BitDemand.Footprint.full]⟩
  | chosen _ cert =>
    obtain ⟨h⟩ := cert
    exact ⟨_,(ViveProofs.Optimization.BitDemand.checked h mem site).2⟩

theorem sameResult (site : p.findProc? root = some q) (policy : RunPolicy) (args : Slots) (m : Memory) (fuel : Nat) :
    (∃ stop, Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (stop,final) ∧
      observed q.decl.args.length stop = seen) ↔
    (∃ stop, exec cfg.read p policy fuel (Machine.frame q args) [] m = .ok (stop,final) ∧
      observed q.decl.args.length stop = seen) := by
  cases cfg with
  | entire => rw [Fields.read,ViveProofs.Optimization.BitDemand.exec_whole]
  | chosen _ cert =>
    obtain ⟨h⟩ := cert
    exact ViveProofs.Optimization.BitDemand.result_iff h (by simpa using site) policy args m fuel

end ViveProofs.Renderer.Views.Group
