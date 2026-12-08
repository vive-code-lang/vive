-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Resize.Prelude
import Vive.Core.Reference.Library.WordVector.Resize.Fill

/-! Compose reserve, extend_to and truncate at the calls made by the
    selected resize worker. The fill begins after a successful reserve. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Resize
open Adapter

private def raw (v : State) : Frame := #[.object v,reg .target,reg .value]

private def fill (c : Fill.Certificate q) :
    Summary (env (s := .grow)) p (entry env q (raw .reserved)) 1 :=
  ⟨true,raw .extended,1,⟨5,5⟩,false,fun x => by
    have lt := x.growing.mpr (.inl rfl)
    have can : (allot x.val).ok := x.granted (.inl rfl)
    have room := enough can
    have spare : x.val.a.toNat ≤ (allot x.val).vec.cap := by unfold count target at room; omega
    have inc : (allot x.val).vec.len ≤ x.val.a.toNat := by rw [size]; exact Nat.le_of_lt lt
    have run := c.fills (p := p) (policy := (env x).policy) (m := (env x).memory 1)
      (b := x.val.b) (valid x.val) inc spare
    have units : (env x).units = count x.val := if_pos lt
    dsimp only
    rw [units,Cost.bound,Nat.add_comm]
    rw [size] at run
    exact run,by intro t; contradiction⟩

private def worker [DecidableEq Instr] (p : Checked) (s : Change) :
    Summarize (env (s := s)) p := fun q f m => do
  if h : s = .grow ∧ f = raw .reserved ∧ m = 1 then
    let c ← Fill.certify? q
    return h.1 ▸ h.2.1 ▸ h.2.2 ▸ fill c.down
  else (initialReader p s).worker q f m

private def pattern (s : Change) : Pattern Mark State where
  args := #[.object .original,reg .target,reg .value,.vacant,.vacant]
  ok := true
  out :=
    let state : State := match s with
      | .same => .original | .truncate => .shorter | .denied => .reserved | .grow => .extended
    #[.object state,reg .target,reg .value,lit (if s = .denied then 1 else 0),lit 0]
  final := if s.growing then 1 else 0

def cases_ [DecidableEq Instr] (p : Checked) : Cases spec Change Mark State p where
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
