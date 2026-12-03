-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Fields
import Vive.Compiler.Correspondence.Tasks.Observe

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Prefix (Exit)
open Scheduler (Activation)
open Reply (Outcome Buffer width)
open Observe (Observer Published destinations)
open Library (word)

variable {e : Exit} {buf : Buffer} {a : Activation} {s ret : Slots}

/-- What a concrete completed run does with the scope outcome.
    On success the named continuation receives the exact payload
    and has the rest of its actual execution in this journal. -/
def Handled (m : Observer q e buf root outputs bytes) (p : Checked) (path : List Scheduling.Side)
    (log : List Stamp) (parent : Option Reference.Value) (finish : Returned) : Outcome → Prop
  | .declined => finish.ok = true ∧ finish.slots[root]? = some parent ∧ Published finish.slots outputs bytes
  | .refused => finish.ok = false ∧ finish.slots[root]? = some parent
  | .values data => ∃ a, a.frame.proc = q ∧ a.stack = [] ∧ a.frame.pc = m.branch.success ∧
      a.frame.slots[root]? = some parent ∧ Reply.fields a.frame.slots (destinations e buf) = data ∧
        Part p path log (.active a) finish

private theorem compare {check : UInt64} (h : Part p path log (.active (resumed a hs bs pc s)) finish)
    (site : a.frame.proc.code[pc]? = some (.step (.cmp .eq (.reg status) (.lit check)) yes no))
    (flag : s[status]? = some (word code)) :
    Part p path log (.active (resumed a hs bs (if code == check then yes else no) s)) finish := by
  apply h.forced site True.intro
  intro cfg policy w
  exact Observe.branch (a := resumed a hs bs pc s) (tick := 0) site flag

private theorem decode (m : Observer a.frame.proc e buf root outputs bytes)
    (incoming : ret[m.status]? = some (word code)) (size : s.size = width a.frame.proc)
    (flag : s[m.here]? = some (word code)) (view_ : s[root]? = some parent)
    (values : Reply.fields s (destinations e buf) = Reply.fields ret buf.payload)
    (empty : a.stack = []) (receive : Part p path log (.active (resumed a hs bs e.yes s)) finish) :
    Handled m p path log parent finish (buf.outcome true ret) := by
  have zero := compare receive m.branch.zero flag
  rw [m.outcome incoming]
  by_cases c : code = 0
  · simp [c] at zero ⊢
    exact ⟨resumed a hs bs m.branch.success s,rfl,empty,rfl,view_,values,zero⟩
  · simp [c] at zero ⊢
    have four := compare zero m.branch.four flag
    by_cases d : code = 4 <;> simp [d] at four ⊢
    · obtain ⟨_,out,part,done,_,fields⟩ := Part.follow m.branch.error_.property (Observe.seeded size) four
      obtain ⟨ok,same⟩ := part.terminal empty done
      change finish.slots = out at same
      exact ⟨ok,same.symm ▸ Observe.written fields view_⟩
    · obtain ⟨no,same⟩ := four.terminal empty m.branch.refused
      change finish.slots = s at same
      exact ⟨no,same.symm ▸ view_⟩

theorem Part.handles {worker : CheckedProc} (m : Observer q e buf root outputs bytes)
    (marker : ret[m.status]? = some (word code)) (parent : ret[0]? = some base) (size : s.size = width q)
    (done : worker.code[pc]? = some (.ret true))
    (h : Part p path log (.active (resumed ((e.invoke q s old).enter worker (e.arguments s) bank) hs bs pc ret)) finish) :
    Handled m p path log base finish (buf.outcome true ret) := by
  obtain ⟨_,_,part⟩ := h.resume done
  obtain ⟨len,flag,view_,values⟩ := m.restores (banks := old) size marker parent
  exact decode (a := (e.invoke q s old).from_) m marker len flag view_ values rfl part

end Vive.Compiler.Correspondence.Tasks.History
