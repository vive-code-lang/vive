-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Resize.Prelude
import Vive.Core.Reference.Library.WordVector.Resize.Fill
import Vive.Core.Reference.Library.Adapter.Segment

/-! Check that growth reaches the reserved fill loop with the exact
    length and capacity. Compose every other route with its selected
    prelude and the caller’s singleton payload. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Resize
open Adapter

private def raw (v : State) : Frame := #[.object v,reg .target,reg .value]
private def start : Frame := #[.object .reserved,reg .target,reg .value,reg .len,reg .count,.vacant]

private theorem enter (x : Input .grow) :
    (env x).slots start = Fill.slots (allot x.val).vec x.val.a x.val.b (count x.val).toUInt64 := by
  rw [Fill.slots,size]; rfl

private theorem loop (c : Fill.Loop q) (x : Input .grow) :
    Returns p (env x).policy (4*(env x).units+1) (site env q 4 start x) ((env x).memory 1) true
      ((env x).slots (raw .extended)) ((env x).memory 1) := by
  have lt := x.growing.mpr (.inl rfl)
  have can : (allot x.val).ok := x.granted (.inl rfl)
  have room := enough can
  have spare : x.val.a.toNat ≤ (allot x.val).vec.cap := by unfold count target at room; omega
  have inc : (allot x.val).vec.len < x.val.a.toNat := by rw [size]; exact lt
  have run := c.fills (p := p) (policy := (env x).policy) (m := (env x).memory 1)
    (b := x.val.b) (d := (count x.val).toUInt64) inc spare
  have units : (env x).units = count x.val := if_pos lt
  rw [units,site,enter]
  rw [size] at run
  exact run

private def summary (c : Fill.Loop q) (setup : Segment (env (s := .grow)) p q (entry env q (raw .original)) 0 4)
    (h : setup.out = start ∧ setup.final = 1) : Summary (env (s := .grow)) p (entry env q (raw .original)) 0 :=
  ⟨true,raw .extended,1,setup.cost.call ⟨0,4⟩,false,fun x => by
    have rest : Returns p (env x).policy (4*(env x).units+1) (site env q 4 setup.out x)
        ((env x).memory setup.final) true ((env x).slots (raw .extended)) ((env x).memory 1) := by
      rw [h.1,h.2]; exact loop c x
    have run := setup.leads x rest
    dsimp only
    rw [Cost.call_bound,show (Cost.mk 0 4).bound (env x).units = 4*(env x).units by simp [Cost.bound]]
    rw [Nat.add_right_comm,Nat.add_assoc]
    exact run,by intro t; contradiction⟩

private def worker [DecidableEq Instr] (p : Checked) (s : Change) :
    Summarize (env (s := s)) p := fun q f m => do
  if h : s = .grow ∧ f = raw .original ∧ m = 0 then
    let c ← Fill.loop? q
    let setup ← (initialReader p .grow).prelude? q 4 (raw .original)
    if e : setup.out = start ∧ setup.final = 1 then
      return h.1 ▸ h.2.1 ▸ h.2.2 ▸ summary c.down setup e
    none
  else (initialReader p s).worker q f m

private def pattern (s : Change) : Pattern Mark State where
  args := #[.object .original,reg .target,reg .value,.vacant,.vacant]
  ok := true
  out :=
    let state : State := match s with
      | .same => .original | .truncate => .shorter | .denied => .reserved | .grow => .extended
    #[.object state,reg .target,reg .value,lit (if s = .denied then 1 else 0),lit 0]
  final := if s.growing then 1 else 0

private def cases_ [DecidableEq Instr] (p : Checked) : Cases spec Change Mark State p where
  all := [.same,.truncate,.denied,.grow]
  covers := by intro s; cases s <;> decide
  classify := classify
  world _ := env
  pattern := pattern
  meaning s x := by
    unfold spec result
    rw [x.property]
    cases s <;> rfl
  reader s := {initialReader p s with worker := worker p s}

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Certificate p proc) :=
  Mutation.certify? (cases_ p) proc .two

end Resize

end Vive.Core.Reference.Library.WordVector
