-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser

/-! A refusal handler is installed within a stack of already opened
    records. Only records opened later belong to its unwind sequence.
    Surface implements this boundary by storing the saved stack depth. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface.Frame (State OpenRecord Compile emit)

structure Rescue where
  target : Option String := none
  records : List OpenRecord := []

def Rescue.enter (r : Rescue) (record : OpenRecord) : Rescue := {r with records := record :: r.records}
def Rescue.install (target : String) : Rescue := {target := some target}

inductive Boundary : List OpenRecord → Nat → List OpenRecord → Prop where
  | install (outer) : Boundary outer outer.length []
  | enter (r) : Boundary full depth pending → Boundary (r::full) depth (r::pending)

theorem Boundary.suffix (b : Boundary full depth pending) :
    ∃ outer, full = pending ++ outer ∧ outer.length = depth := by
  induction b with
  | install outer => exact ⟨outer, rfl, rfl⟩
  | enter r _ ih =>
    obtain ⟨outer, eq, len⟩ := ih
    exact ⟨outer, by rw [eq]; rfl, len⟩

theorem Boundary.unwinds (b : Boundary full depth pending) :
    full.take (full.length - depth) = pending := by
  obtain ⟨outer, rfl, rfl⟩ := b.suffix
  simp

def unwindTo (site : Surface.Site) (records : List OpenRecord) (target : String) : Compile Unit := do
  for record in records do emit site record.pack
  if target.isEmpty then emit site ["return","err"] else emit site ["jump",target]

private theorem emitFailure_eq (s : State) :
    Surface.Frame.emitFailure site s =
      let plan := s.recoveryLabel.getD (s.failureLabel, 0)
      unwindTo site (s.opened.take (s.opened.length - plan.2)) plan.1 s := by
  unfold Surface.Frame.emitFailure
  change (match s.recoveryLabel.getD (s.failureLabel, 0) with
    | (target, keep) => unwindTo site (s.opened.take (s.opened.length - keep)) target) s = _
  cases s.recoveryLabel.getD (s.failureLabel, 0)
  rfl

/-- The production failure expansion restores exactly the ordered records
    opened since installing the matching continuation. -/
theorem emitFailure_unwinds (s : State) (r : Rescue)
    (handler : s.recoveryLabel.getD (s.failureLabel, 0) = (r.target.getD s.failureLabel, depth))
    (opens : Boundary s.opened depth r.records) :
    Surface.Frame.emitFailure site s = unwindTo site r.records (r.target.getD s.failureLabel) s := by
  rw [emitFailure_eq, handler]
  dsimp only
  rw [opens.unwinds]

end Vive.Compiler.Correspondence.Framed
