-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Checksum.Storage

/-! At the group invocation, dispatch derives all indexed
    results from the repeated task. Refusal preserves the
    whole job buffer. At retirement, the selected release
    restores the store before the temporary token existed. -/
namespace Vive.Core.Reference.Library.TaskGroup.Checksum

open Interleaving.CallTree (cut cut_at projectedOracle Waiting boundary)
open Interleaving.Hosted (Driver)
open Scheduled.Public (Report)
variable {d : Driver σ} {load : σ → Store} {x : Request} {h k : Store}

abbrev Contract (s : Plan src p q) (x : Request) := Scheduled.Public.Contract s.methods.linked.group_.methods x.group
abbrev run (d : Driver σ) (load : σ → Store) (p : Checked) (q : CheckedProc) (pt : Point) (ctx : Sample phase) :=
  Runs (boundary p) q pt (cut d load p ctx.x.policy) ctx

theorem Contract.move {raw : Provider.Oracle Store} {s : Plan src p q} (c : Contract s x raw) (same : y.group.buffer = x.group.buffer) :
    Contract s y raw := ⟨c.ports,by rw [same]; exact c.create,by rw [same]; exact c.accepted,by rw [same]; exact c.refused⟩

theorem Terminal.result {t : Sample phase} (f : TokenMethod p .release) (provided : Ports p (projectedOracle d load) id j ty)
    (path : Terminal phase p q pt f.method.name n tag cells) (fresh : h.tokens t.x.key = none)
    (exec : run d load p q pt t (opened h t.x.key flag) stop mem k) :
    Lane.ReturnsAs stop tag ((env t).slots cells) ∧ mem = memory t.x n ∧ k = h := by
  obtain ⟨out,mid,sent,continue_⟩ := path.close.replies exec
  obtain ⟨kept,yes,reply,rfl⟩ := f.released provided fresh sent
  have suffix_ := continue_ unused rfl reply
  rw [yes] at suffix_
  obtain ⟨final_,eq,visible_,mem_,last⟩ := path.done_.output (x := t.update out.mem) suffix_
  rw [t.retains] at visible_
  exact ⟨⟨final_,eq,visible_⟩,mem_.trans kept,last⟩

theorem hosted {method : Dialogue.Method p dst} (plain : method.proc.decl.nativeLeaf = none)
    (link : Repeated.Linked src p method.proc) (term : x.step = link.task.step)
    (given : Scheduled.Public.Contract link.group_.methods x.group (projectedOracle d load)) (wait : Waiting d load)
    (sent : cut d load p x.policy (.external method.name) x.group.args x.mem (opened h x.key false) reply k) :
    ∃ visible, Prefix visible reply.slots ∧ k = opened h x.key false ∧
      visible = (if reply.ok then Repeated.full x.group (fun i => .word (x.worker i)) else x.group.args) ∧
      Report link.group_.methods x.group (opened h x.key false) 0 false (.returned reply.ok visible) reply.mem k := by
  have live : Group.live x.group (opened h x.key false) 0 false := opened_live
  have jobs : x.group.jobs = Repeated.batch x.size (Repeated.items seed (fun _ => x.rounds)) := rfl
  have receipt := link.group_.plan.result (given.service (link.valid jobs) wait) live ((cut_at method.found plain).mp sent)
  obtain ⟨b,values,eq⟩ := Group.Report.returned receipt
  rw [eq] at receipt
  rw [← Group.Report.size receipt] at eq
  obtain ⟨rfl,layout⟩ := Scheduled.visible_prefix eq
  refine ⟨values,layout,?_⟩
  cases flag : reply.ok
  · rw [flag] at receipt
    obtain ⟨eq,kept,_⟩ := receipt.failure
    exact ⟨kept,eq,receipt⟩
  · rw [flag] at receipt
    obtain ⟨eq,kept⟩ := link.task.group live jobs (receipt.success live)
    have val : link.task.output seed (fun _ => x.rounds) = fun i => .word (x.worker i) := by
      funext i
      simp only [Repeated.Plan.output,Repeated.Plan.answer,Request.worker,item,term]
    rw [val] at eq
    exact ⟨kept,eq,receipt⟩

end Vive.Core.Reference.Library.TaskGroup.Checksum
