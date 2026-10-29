import Vive.Deadlock.Effects

namespace NetworkEffects

open Vive.Deadlock

private def casesOf (cycle : Bool) (first second : UInt64) (yes no : Bool) : Network 2 2 where
  tx := id
  rx := fun ch => if ch = 0 then 1 else 0
  payload := fun ch => if ch = 0 then .word else .bit
  script := fun i =>
    if i = 0 then [.send 0 (.word first), .send 0 (.word second), .recv 1 .bit, .recv 1 .bit]
    else if cycle then [.send 1 (.bit yes), .send 1 (.bit no), .recv 0 .word, .recv 0 .word]
    else [.recv 0 .word, .send 1 (.bit yes), .recv 0 .word, .send 1 (.bit no)]

private def signature (cycle : Bool) : Effects 2 2 where
  tx := id
  rx := fun ch => if ch = 0 then 1 else 0
  payload := fun ch => if ch = 0 then .word else .bit
  script := fun i =>
    if i = 0 then [.send 0 .word, .send 0 .word, .recv 1 .bit, .recv 1 .bit]
    else if cycle then [.send 1 .bit, .send 1 .bit, .recv 0 .word, .recv 0 .word]
    else [.recv 0 .word, .send 1 .bit, .recv 0 .word, .send 1 .bit]

private theorem shape (flag : Bool) (left right : UInt64) (a b : Bool) :
    (casesOf flag left right a b).effects = signature flag := by
  cases flag <;> unfold casesOf signature Network.effects <;>
    congr 1 <;> funext i <;> by_cases h : i = 0 <;> simp [h, Cmd.action, Vive.Protocol.Value.kind]

/-- This one type-level check works for every pair of 64-bit words and either Boolean reply. -/
example (left right : UInt64) (a b : Bool) :
    certificate (casesOf false left right a b) [0,1,0,1,0,1,1,0] = true :=
  certificate_of_effects (shape false left right a b) (by decide)

/-- Changing only the order of the server's operations makes every payload instance inadmissible. -/
example (left right : UInt64) (a b : Bool) : infer (casesOf true left right a b) = none := by
  cases result : infer (casesOf true left right a b) with
  | none => rfl
  | some order =>
    obtain ⟨w, accepted⟩ := (infer_effects_iff _).mpr ⟨order, result⟩
    rw [shape] at accepted
    have denied : (signature true).infer = none := by decide
    simp [denied] at accepted

end NetworkEffects

private def printNetwork (name : String) (p : Vive.Deadlock.Network 2 2) : IO Unit := do
  let inferred := match p.effects.infer with
    | none => "none"
    | some order => String.intercalate "," (order.map (fun (t : Fin 2) => toString t.val))
  IO.println s!"{name} schedule {inferred}"
  for worker in ([0, 1] : List (Fin 2)) do
    for action in p.script worker do
      match action with
      | .send ch v => IO.println s!"{name} {worker.val} send {ch.val} {v.bits}"
      | .recv ch _ => IO.println s!"{name} {worker.val} recv {ch.val}"

def main : IO Unit := do
  printNetwork "pipeline" Vive.Deadlock.Example.pipeline
  printNetwork "cycle" Vive.Deadlock.Example.cycle
