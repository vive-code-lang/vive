-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Resize.Slots

/-! Supply nested call summaries for capacity preparation and
    truncation. The wrap call selects the first editable physical
    slot from the head and the logical suffix index. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Resize
open Adapter

abbrev Worker (p : Checked) (q : CheckedProc) (k : Kind) (α : Type := UInt64) [Resident α] := Implementation (k.raw (α:=α)) p q
abbrev Truncate (p : Checked) (α : Type) [Resident α] := (proc : CheckedProc) → Option (Worker p proc .cut α)
private abbrev envCut := env (α:=α) .resize (.start .cut)
private abbrev envGrow (ok) := env (α:=α) .resize (.start (.grow ok))
private def reserving (t : State) : Frame := #[pack t,reg .count]

private def cutSummary (c : Worker p proc .cut α) : Summary (envCut (α:=α)) p (entry envCut proc (args α .cut .original)) 0 :=
  ⟨true,args α .cut .shrunk,1,c.cost,false,fun x => by
    have run := c.executes x.val
    unfold Kind.raw at run; rw [truncate] at run
    exact run,by intro no; contradiction⟩

private def reserveSummary (ok) (c : Reserve.Worker p proc .reserve α) :
    Summary (envGrow (α:=α) ok) p (entry (envGrow ok) proc (reserving .original)) 0 :=
  ⟨ok,reserving .prepared,1,c.cost,false,fun x => by
    let r := x.val
    have run := c.executes (more r)
    change Returns p r.policy (c.cost.bound 0) (Machine.frame proc (Reserve.params r.deq (more r))) r.mem
      (reserve r).ok (Reserve.params (reserve r).deq (more r)) (reserve r).mem at run
    have enabled : (reserve r).ok = ok := (holds x.property).2
    rw [enabled] at run; exact run,by intro no; contradiction⟩

private theorem startCut (x : Input α .cut (.start .cut)) :
    DequeRead.wrapped (x.val.deq.head+target x.val).toUInt64 x.val.deq.cap.toUInt64 =
      (x.val.deq.pos (target x.val)).toUInt64 :=
  x.val.valid.wrap _ (Nat.le_trans (Nat.le_of_lt (holds x.property)) x.val.valid.bound)

private theorem startGrow (x : Input α .resize (.start (.grow true))) :
    let v := (reserve x.val).deq
    DequeRead.wrapped (v.head+x.val.deq.len).toUInt64 v.cap.toUInt64 = (v.pos x.val.deq.len).toUInt64 := by
  have ok : (reserve x.val).deq.Valid := (Reserve.preserves (more x.val) false).valid
  have h := enough (holds x.property).2
  exact ok.wrap _ (by omega)

private def reserving? [DecidableEq Instr] (ok) (p : Checked) : Summarize (envGrow (α:=α) ok) p :=
  fun proc f m => do
    if h : m=0 ∧ f=reserving .original then
      let c ← Reserve.worker? p proc .reserve α
      return h.1 ▸ h.2 ▸ reserveSummary ok c
    none

def worker [DecidableEq Instr] (p : Checked) (cut? : Truncate p α) : (k : Kind) → (s : Phase) → Summarize (env (α:=α) k s) p
  | .cut,.start .cut => Wrap.worker (.ref .sum) (.ref .oldCap) (.ref .pos) startCut
  | .resize,.start .cut => fun proc f m => do
    if h : m=0 ∧ f=args α .cut .original then
      let c ← cut? proc
      return h.1 ▸ h.2 ▸ cutSummary c
    none
  | .resize,.start (.grow true) => fun proc f m =>
    reserving? true p proc f m <|> Wrap.worker (env := envGrow true) (.ref .sum) (.ref .cap) (.ref .pos) startGrow proc f m
  | .resize,.start (.grow false) => reserving? false p
  | _,_ => fun _ _ _ => none

end Resize

end Vive.Core.Reference.Library.WordDeque
