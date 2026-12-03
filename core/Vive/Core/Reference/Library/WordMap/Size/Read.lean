-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Size.Reader
import Vive.Core.Reference.Library.Adapter.Partition

/-! Public resize operations publish a tagged scalar result, retaining
    the map and the argument snapshot even on refusal. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Size

open Adapter
variable {q : Operation} {s : Status}

def signature (q : Operation) (proc : CheckedProc) := Shape proc false (if q = .fit then 0 else 1) 2
instance (q : Operation) (proc : CheckedProc) : Decidable (signature q proc) := by unfold signature; infer_instance

structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  shape : signature q proc
  cost : Cost
  manages : ∀ r : Request q, Returns p r.policy (cost.bound r.units) (Machine.frame proc r.args) r.mem
    true r.output r.outcome.mem

private def map (b : Bool) : Slot := (Payload.tuple [.atom b,.word (.ref (mark b))]).symbol
private def frame (q : Operation) (m tag out : Slot) : Frame :=
  if q = .fit then #[m,tag,out] else #[m,.word (.ref .arg),tag,out]

private def input (q : Operation) := frame q (map false) .vacant .vacant
private def out (q : Operation) (s : Status) :=
  frame q (map s.moves) (.word (.lit (if s.ok q then 0 else 1))) (.word (.lit 0))
private def mem (s : Status) := if s.moves then 1 else 0

private theorem args (x : Sample q s) : (env x).slots (input q) = x.val.args := by
  cases q <;> rfl

private theorem physical (x : Sample q s) :
    (env x).value (map s.moves) = some x.val.outcome.table.owner ∧ (env x).memory (mem s) = x.val.outcome.mem := by
  cases h : s.moves
  · obtain ⟨t,m⟩ := x.val.stable ((moves x).symm.trans h)
    rw [t,m,mem,h]
    exact ⟨rfl,rfl⟩
  · rw [mem,h]; exact ⟨rfl,rfl⟩

private theorem result (x : Sample q s) : (env x).slots (out q s) = x.val.output := by
  have same := (physical x).1
  unfold out frame Request.output
  rw [ok x]
  split <;> rw [←same] <;> rfl

private def Correct (p : Checked) (proc : CheckedProc) (q : Operation) (s : Status) (n fuel : Nat) :=
  ∀ x : Sample q s, x.val.units = n →
    Returns p x.val.policy fuel (Machine.frame proc x.val.args) x.val.mem true x.val.output x.val.outcome.mem

private def validate [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) (s : Status) :
    Option (Plan (Correct p proc q s)) := do
  let proof ← (reader p q s).check proc (input q) (out q s) true (final := mem s)
  return ⟨proof.cost,fun _ _ enough x same => by
    rw [←same] at enough
    have run := (proof.executes x).extend enough
    rw [entry,args,result,(physical x).2] at run
    exact run⟩

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) := do
  if shape : signature q proc then
    let all ← Plan.partition Status.all Status.covers (validate p proc q)
    return ⟨shape,all.cost,fun r => all.proves _ _ (Nat.le_refl _) r.status ⟨r,rfl⟩ rfl⟩
  none

end Size

end Vive.Core.Reference.Library.WordMap
