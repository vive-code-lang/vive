-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Order.Compare
import Vive.Core.Reference.Library.Bytes.Order.Guard.Loop
import Vive.Core.Reference.Library.Adapter.Reader

/-! Check ordered comparisons and the equality bit through public wrappers. -/
namespace Vive.Core.Reference.Library.Bytes.Order
open Adapter
open PrefixWorker (args outputs)

inductive Query where | equal | compare
  deriving Repr, DecidableEq

def Query.answer (q : Query) (p : Pair) : UInt64 := match q with | .compare => p.order | .equal => p.equal

structure Read (k : Checked) (proc : CheckedProc) (q : Query) where
  signature : proc.decl.args.map (fun s => (s.ty,s.live)) = [(.bytes,true),(.bytes,true),(.word,false)]
  cost : Cost
  runs : ∀ (p : Pair), p.Sized → ∀ policy,
    Returns k policy (cost.bound p.common) (Machine.frame proc (args p)) p.memory true (outputs p (q.answer p)) p.memory

namespace Read
private inductive Side where | left | right
  deriving DecidableEq

private abbrev Frame := Template Unit Side
private def inputs : Frame := #[.object .left,.object .right,.vacant]
private def result (v : Number Unit) : Frame := #[.object .left,.object .right,.word v]

private structure Sample (status : Bool) where
  pair : Pair
  fits : pair.Sized
  same : Guard.same pair = status
  policy : RunPolicy

private def env (d : Sample status) : Env Unit Side where
  scalar _ := d.pair.order
  object
    | .left => .byteView d.pair.left
    | .right => .byteView d.pair.right
  policy := d.policy
  memory _ := d.pair.memory
  units := d.pair.common

private def summary (d : Compare.Certificate k proc) :
    Summary (env (status := status)) k (entry env proc inputs) m :=
  ⟨true,result (.ref ()),m,⟨16,6⟩,false,fun x => by
    change Returns _ _ (16+6*x.pair.common) _ _ _ _ _
    rw [Nat.add_comm 16]
    exact d.compares x.pair x.fits,by intro h; contradiction⟩

private def worker? [DecidableEq Instr] (status : Bool) (p : Checked) :
    Summarize (env (status := status)) p := fun proc s _ => do
  if h : s = inputs then return h ▸ summary (← Compare.certify? p proc)
  none

private def reader [DecidableEq Instr] (status : Bool) (k : Checked) : Reader (env (status := status)) k where
  worker := worker? status k
  primitive op s m := match op with
    | .equalViews dst a b =>
      if h : s.object? a = some .left ∧ s.object? b = some .right then
        some ⟨true,s.set! dst (.word (.lit (if status then 1 else 0))),m,fun x => by
          have left : liveAt ((env x).slots s) a = .ok (.byteView x.pair.left) := Env.held (env x) h.1
          have right : readByteView ((env x).slots s) b = .ok x.pair.right := by
            simp only [readByteView,Env.held _ h.2,bind,Except.bind]; rfl
          have test : equalViewValues ((env x).slots s) ((env x).memory m) a b = .ok status := by
            change equalViewValues _ x.pair.memory _ _ = _
            rw [Guard.result x.pair left right,x.same]
          simp only [runOp,test,Env.put,bind,Except.bind,pure,Except.pure]
          rfl⟩
      else none
    | _ => none

private def out (q : Query) (status : Bool) := result <| match q with
  | .equal => .lit (if status then 1 else 0)
  | .compare => .ref ()

private theorem concrete (d : Sample status) :
    (env d).slots (out q status) = outputs d.pair (q.answer d.pair) := by
  cases q with
  | compare => rfl
  | equal =>
    unfold out
    simp only [← d.same,Guard.same,decide_eq_true_eq]
    rfl

private abbrev Admitted (k : Checked) (proc : CheckedProc) (q : Query) (status : Bool) :=
  CheckedReturn (env (status := status)) k proc inputs (out q status) true false 0 0

private def validate [DecidableEq Instr] (k : Checked) (proc : CheckedProc) (q : Query) (status : Bool) :
    Option (Admitted k proc q status) := (reader status k).check proc inputs (out q status) true

private theorem Admitted.ok (a : Admitted k proc q status) (d : Sample status) (bound : a.cost.bound d.pair.common ≤ fuel) :
    Returns k d.policy fuel (Machine.frame proc (args d.pair)) d.pair.memory true (outputs d.pair (q.answer d.pair)) d.pair.memory := by
  have ran := (a.executes d).extend bound
  rw [concrete] at ran
  exact ran

def certify? [DecidableEq Instr] (k : Checked) (proc : CheckedProc) (q : Query) : Option (Read k proc q) := do
  let signature ← if h : proc.decl.args.map (fun s => (s.ty,s.live)) = [(.bytes,true),(.bytes,true),(.word,false)] then
    some (PLift.up h) else none
  let different ← validate k proc q false
  let equal ← validate k proc q true
  return ⟨signature.down,different.cost.join equal.cost,by
    intro p sized policy
    cases h : Guard.same p with
    | false => exact different.ok ⟨p,sized,h,policy⟩ (Cost.left ..)
    | true => exact equal.ok ⟨p,sized,h,policy⟩ (Cost.right ..)⟩

end Read
end Vive.Core.Reference.Library.Bytes.Order
