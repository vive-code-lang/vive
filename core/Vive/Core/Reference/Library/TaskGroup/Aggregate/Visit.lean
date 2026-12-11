-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Frames
import Vive.Core.Reference.Library.Transfer.Visit
import Vive.Core.Reference.Library.TaskGroup.TokenMethod

/-! Use the actual prepared operands at each boundary.
    The selected response determines new symbolic values
    while preserving every retained caller slot. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

open Interleaving.CallTree (Boundary cut projectedOracle Waiting boundary)
open Interleaving.Hosted (Driver)
variable {c : Config} {x : Request c} {d : Driver σ} {load : σ → Store} {h k : Store}

abbrev Visit (c : Config) (p : Checked) (q : CheckedProc) (phase : Phase) (pt : Point) (name : String) (inputs : Cells)
    (m := 0) := Transfer.Visit (env c phase) (boundary p) q pt name inputs m

def visit? (c : Config) (view : Boundary p) (q : CheckedProc) (phase : Phase) (pt : Point) (name : String) (inputs : Cells)
    (m := 0) : Option (Visit c p q phase pt name inputs m) :=
  view.read fun graph => Transfer.visit? (reader graph c phase) q pt name inputs m

abbrev Exec (d : Driver σ) (load : σ → Store) (p : Checked) (q : CheckedProc) (pt : Point) (ctx : State c) :=
  Active p q (cut d load p ctx.x.policy) pt ctx

theorem Visit.receive {s : State c} (v : Visit c p q phase pt name inputs) (ok : s.valid phase)
    (exec : Exec d load p q pt s h stop mem k) :
    ∃ saved resp mid, cut d load p s.x.policy (.external name) ((s.save saved).view.slots inputs) s.x.mem h resp mid ∧
      ∀ (t : State c) (cells : Cells), t.x.mem = resp.mem → t.x.policy = s.x.policy →
        (t.save saved).view.slots v.call.pre.out = (s.save saved).view.slots v.call.pre.out →
        cells.size = inputs.size → Prefix ((t.save saved).view.slots cells) resp.slots →
        Exec d load p q (v.next resp.ok cells) t mid stop mem k := by
  obtain ⟨saved,at_⟩ := exec
  let val : Sample c phase := ⟨s.save saved,s.saved_ok ok⟩
  obtain ⟨resp,mid,sent,resume_⟩ := v.call.replies (x := val) at_
  rw [v.memory_] at sent
  refine ⟨saved,resp,mid,sent,fun t cells same pol prior fit shape => ?_⟩
  have tail := resume_ (t.save saved).view v.call.pre.out cells prior fit shape
  refine ⟨saved,?_⟩
  change Provider.Execution _ t.x.policy _ _ [] t.x.mem _ _ _ _
  rw [same,pol]
  exact tail

abbrev Finish (c : Config) (p : Checked) (q : CheckedProc) (pt : Point) (tag : Bool) (vals : Cells) (m := 0) :=
  Transfer.Finish (env c .idle) (boundary p) q pt tag vals m

def finish? (c : Config) (view : Boundary p) (q : CheckedProc) (pt : Point) (tag : Bool) (vals : Cells) (m := 0) :
    Option (Finish c p q pt tag vals m) :=
  view.read fun graph => Transfer.finish? (reader graph c .idle) q pt tag vals m

def Exit (tag : Bool) := if tag then final_ else request
def visible (s : State c) (tag : Bool) := if tag then output s.x.workers s.x.reject s.acc else s.x.args
private theorem exiting (s : State c) (tag : Bool) : s.view.slots (Exit tag) = visible s tag := by cases tag <;> rfl

structure Terminal (c : Config) (p : Checked) (q : CheckedProc) (pt : Point) (phase : Phase) (release : String)
    (tag : Bool) (m : Nat) where
  close : Visit c p q phase pt release live m
  done_ : Finish c p q (close.next true unused) tag (Exit tag) m

def terminal? (c : Config) (view : Boundary p) (q : CheckedProc) (pt : Point) (phase : Phase) (release : String)
    (tag : Bool) (m : Nat) : Option (Terminal c p q pt phase release tag m) := do
  let close ← visit? c view q phase pt release live m
  return ⟨close,←finish? c view q (close.next true unused) tag (Exit tag) m⟩

theorem Terminal.returned {s : State c} (f : TokenMethod p .release)
    (path : Terminal c p q pt phase f.method.name tag m) (ok : s.valid phase)
    (given : Ports p (projectedOracle d load) id j ty) (avail : h.tokens s.x.key = none)
    (exec : Exec d load p q pt s (opened h s.x.key flag) stop mem k) :
    Lane.ReturnsAs stop tag (visible s tag) ∧ mem = s.memory m ∧ k = h := by
  obtain ⟨saved,at_⟩ := exec
  let t := s.save saved
  let val : Sample c phase := ⟨t,s.saved_ok ok⟩
  obtain ⟨resp,mid,sent,resume_⟩ := path.close.call.replies (x := val) at_
  rw [path.close.memory_] at sent
  obtain ⟨kept,yes,shape,rfl⟩ := f.released given avail sent
  have tail := resume_ t.view path.close.call.pre.out unused rfl rfl shape
  rw [yes,kept] at tail
  let done_ : Sample c .idle := ⟨t,True.intro⟩
  obtain ⟨out,eq,slots,memory,last⟩ := path.done_.output (x := done_) tail
  have old : t.memory m = s.memory m := by cases m <;> rfl
  have see : (env c .idle done_).slots (Exit tag) = visible s tag := exiting t tag
  rw [see] at slots
  exact ⟨⟨out,eq,slots⟩,memory.trans old,last⟩

end Vive.Core.Reference.Library.TaskGroup.Aggregate
