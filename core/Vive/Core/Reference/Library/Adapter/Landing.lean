-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Segment

/-! Check a loop boundary against the known fields of its invariant.
    Private fields are available to the continuation as exact saved slots. -/
namespace Vive.Core.Reference.Library.Adapter
variable {W V : Type}

open Machine
variable {I : Type} {e : World I W V} {p : Checked} {q : CheckedProc} {f : I → Machine.Frame}

structure Landing (e : World I W V) (p : Checked) (q : CheckedProc) (f : I → Machine.Frame)
    (start stop : Nat) (invariant : Template W V) (after : Nat) where
  cost : Cost
  reaches : ∀ x, ∃ saved, Leads p (e x).policy (cost.bound (e x).units) (f x) ((e x).memory start)
    ⟨q,stop,((e x).withSaved saved).slots invariant⟩ ((e x).memory after)

-- Share the field comparisons across the symbolic phases of each loop.
@[nospecialize] def Segment.land? [DecidableEq W] [DecidableEq V] (path : Segment e p q f start stop)
    (target : Template W V) (m := 0) : Option (Landing e p q f start stop target m) :=
  if h : path.final = m ∧ Template.overlay path.out target = path.out then
    some ⟨path.cost,fun x => by
      refine ⟨(e x).slots path.out,?_⟩
      rw [←Env.agrees (e x) h.2,←h.1]
      exact path.leads x⟩
  else none

structure Completion (e : World I W V) (p : Checked) (f : I → Machine.Frame) (start : Nat)
    (ok : Bool) (out : Template W V) (after : Nat) where
  cost : Cost
  runs : ∀ x, Returns p (e x).policy (cost.bound (e x).units) (f x) ((e x).memory start)
    ok ((e x).slots out) ((e x).memory after)

@[nospecialize] def Summary.finish? [DecidableEq W] [DecidableEq V] (path : Summary e p f start) (ok : Bool)
    (out : Template W V) (m := 0) : Option (Completion e p f start ok out m) :=
  if h : path.ok = ok ∧ path.final = m ∧ path.out.toList.take out.size = out.toList then
    some ⟨path.cost,fun x => by
      obtain ⟨slots,ran,full⟩ := path.returns x
      exact ⟨slots,by rwa [h.1,h.2.1] at ran,(e x).truncate h.2.2 full⟩⟩
  else none

end Vive.Core.Reference.Library.Adapter
