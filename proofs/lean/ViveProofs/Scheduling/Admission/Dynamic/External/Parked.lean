-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.First
import ViveProofs.Scheduling.Admission.Dynamic.External.Unbounded

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
namespace WordService
def parked (advance : σ → σ) : Generator σ := fun _ _ x => (none,advance x)

theorem paused (advance : σ → σ) (frames : Native.ScalarC.Hosted.Catalog) : Paused (build frames (parked advance)) := by
  intro key args mem x
  cases key <;> try exact ⟨x,rfl⟩
  case external name =>
    cases h : frames name
    · exact ⟨x,by simp [build,poll,h]⟩
    · exact ⟨advance x,by simp [build,poll,h,fill,parked]⟩

end WordService

namespace Translation
variable {α σ : Type} {src : Result α} {compiled : Result Checked} {name target : String}
  {meaning : α → Lexical.Borrowed.Program} {nominal : Bool} {xs : Actuals}
  (c : Translation meaning src compiled name target nominal) (ok : c.workers.valid xs) (separated : c.workers.Separated xs)
include c ok separated

/-- A terminating lexical probe that changed its supplier state
    certifies an infinite real hosted run when all native calls
    instead keep waiting, even as those waits advance the host. -/
theorem parked (coverage : WordService.covers layouts c.graph) {advance : σ → σ} {x z : Store σ}
    {poll : Poller σ} (r : interpret (src.map meaning) pol poll fuel tries name xs x = some (log,v,z))
    (changed : z.2.2 ≠ x.2.2) :
    Running compiled target (driver (WordService.build layouts (WordService.parked advance))) cfg pol xs x.1 x.2.2 := by
  have run := c.reads.mp ⟨_,_,_,r⟩
  have fit := shaped c.workers.toSequential run
  have signal_ := first_request (WordService.paused advance layouts) run changed
  apply (c.word_unbounded ok separated fit coverage _).mp
  exact ⟨_,x.2.1,c.origin,.inr signal_⟩

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
