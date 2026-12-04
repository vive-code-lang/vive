-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Into.Endpoints
import Vive.C.Compaction.Finish.Execution

/-! The recovery worker calls the emitted compact finish loop, then
publishes its buffer and returns. The callee's exact threshold is
part of the enclosing worker's budget. -/
namespace Vive.C.Compaction.Into
open Core.Compaction.Finish (cost)
variable {w child : Worker} {plan : Finish.Plan} {s : State α} {c : Cursor α} {lookup : Lookup}

theorem Form.recover (f : Form w t (.recover fn)) (found : lookup fn = some child) (fin : Finish.Form child plan)
    (ready : s resident = some (.cursor c)) (model : c.Models cap logical) :
    ∃ post, w.Completes lookup w.entry s ⟨true,post,cost logical+3,[]⟩ ∧
      post dst = some (.buffer c.compacted) ∧ ∀ i, i ≠ tmp → i ≠ dst → post i = s i := by
  let formals := Operands.mk plan.cursor plan.output
  let arg := operands.copy formals (loaded s c) (fun _ => none)
  have params : child.formals = some formals := by rw [Worker.formals,fin.params]; rfl
  have init : arg.cursor plan.cursor = some c := by
    simp [arg,operands,formals,Operands.copy,State.cursor,loaded]
  obtain ⟨out,ran,buf,_⟩ := fin.counted model init
  let post := formals.copy operands out (loaded s c)
  refine ⟨post,?_,?_,?_⟩
  · have ret : w.Completes lookup "L2" post ⟨true,post,1,[]⟩ := .ret f.fetch
    have step := Worker.Completes.invoke (w := w) (pc := "L1") (args := operands)
      (s := loaded s c) (yes := "L2") (no := "L2") f.fetch found params (ran lookup) ret
    have end_ := step.copy (pc := "L0") f.fetch ready
    rw [f.entry]
    have count_ : 1 + (cost logical+1) + 1 = cost logical+3 := by omega
    simpa only [Exit.after,List.nil_append,count_] using end_
  · simpa [post,formals,operands,Operands.copy,show dst ≠ tmp by decide] using buf
  · intro i x y; simp [post,operands,formals,Operands.copy,loaded,x,y]

end Vive.C.Compaction.Into
