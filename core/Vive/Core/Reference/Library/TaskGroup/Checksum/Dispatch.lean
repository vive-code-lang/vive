-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Checksum.Calls

/-! Compose construction, dispatch and reduction across the
    call to the actual scheduled group. Each indexed value
    contributes exactly once to the weighted checksum. -/
namespace Vive.Core.Reference.Library.TaskGroup.Checksum

open Interleaving.CallTree (cut projectedOracle Waiting boundary)
open Interleaving.Hosted (Driver)
variable {d : Driver σ} {load : σ → Store} {x : Request} {h k : Store}
  (s : Plan src p q) (contract : Contract s x (projectedOracle d load))
  (wait : Waiting d load) (term : x.step = s.term)

include contract wait term
theorem Plan.dispatch (funds : x.init.1 = true) (fresh : h.tokens x.key = none)
    (exec : run d load p q s.fill.exit (ready x.funded saved) (opened h x.key false) stop mem k) :
    ReturnedAs x h stop mem k := by
  let t := ready x.funded saved
  obtain ⟨reply,after,sent,next⟩ := s.run_.replies exec
  rw [Sample.calls] at sent
  obtain ⟨vals,prefix_,same,eq,rep⟩ := hosted (x := x.funded) s.methods.ordinary s.methods.linked term
    (contract.move (y := x.funded) rfl) wait sent
  let stage := t.update reply.mem
  let y := {x with mem := reply.mem}
  cases tag : reply.ok
  · rw [tag] at eq rep
    have layout : Prefix ((env t).slots runArgs) reply.slots := by
      rw [t.calls]
      rwa [eq] at prefix_
    have run_ := next runArgs rfl layout
    rw [tag,same] at run_
    have fail : run d load p q (s.run_.next false runArgs) (ready y saved) (opened h x.key false) stop mem k := run_
    obtain ⟨out,rfl,restore⟩ := s.declined.result (t := ready y saved) s.methods.release (contract.ports 0) fresh fail
    exact ⟨restore,false,out,decline funds rep.failure.2.2⟩
  · rw [tag] at eq rep
    have layout : Prefix ((env t).slots returned) reply.slots := by
      rw [t.reply]
      rwa [eq] at prefix_
    have run_ := next returned rfl layout
    rw [tag,same] at run_
    obtain ⟨more,done_⟩ := s.collect.runs stage run_
    obtain ⟨out,rfl,restore⟩ := s.final_.result (t := ready y more) s.methods.release (contract.ports 0) fresh done_
    exact ⟨restore,true,out,deliver funds rep⟩

omit contract wait term

def Request.start (x : Request) : Sample .idle := ⟨x,0,True.intro,#[]⟩
def Request.attempt (x : Request) (tag : x.init.1 = b) : Sample (.alloc b) := ⟨x,0,tag,#[]⟩

include contract wait term
theorem Plan.started (fresh : h.tokens x.key = none)
    (exec : run d load p q (s.create.next true tokenArgs) x.start (opened h x.key false) stop mem k) :
    ReturnedAs x h stop mem k := by
  cases tag : x.init.1
  · obtain ⟨out,rfl,restore⟩ := s.denied.result (t := x.attempt tag) s.methods.release (contract.ports 0) fresh exec
    exact ⟨restore,false,out,Checksum.refused tag⟩
  · obtain ⟨saved,run_⟩ := s.fill.runs (x.attempt tag) exec
    exact s.dispatch contract wait term tag fresh run_

end Vive.Core.Reference.Library.TaskGroup.Checksum
