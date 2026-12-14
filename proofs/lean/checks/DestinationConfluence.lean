-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import ViveProofs.HostEntry.Schedules

/-! In the contest either worker may win the sole reservation. The
    result reports whether the resident matches the winner. In the
    scatter each worker receives its own reserved position. -/
open Vive.Core Reference
open ViveProofs.HostEntry.Decisions
open ViveProofs.Concurrency.Decisions (Diagram Budget)

private def report (ok : Bool) (out : List (String × UInt64)) : Diagram Observation :=
  .value (⟨ok,out,1,0,#[],0,none⟩,#[])

private def expected (size : Nat) (name : String) (admitted refused : UInt64) :=
  Diagram.ask (.request size 0)
    (.ask .admit (report true [(name,admitted)]) (report true [(name,refused)]))
    (report false [])

private def check (p : Checked) (name : String) (limit : Budget) (d : Diagram Observation) :
    Result {c : Certificate p name [] limit // ∀ policy, c.outcome policy = d.read policy} := do
  let c ← certify p name [] limit
  if h : c.answers.val = d then return ⟨c,fun policy => congrArg (Diagram.read policy) h⟩
  throw s!"unexpected policy-dependent observation of {name}"

private def resident (c : Certificate p name [] b) (tick n : Nat) : Option UInt64 := do
  let (.returned (.returned true slots) ..,_) ← (c.run {} (List.replicate n tick)).toOption | none
  let index ← c.entry.proc.decl.slots.findIdx? (·.name == "item")
  (readInteger slots (.reg index)).toOption

private def live (c : Certificate p name [] b) (tick n : Nat) : Bool :=
  match c.run {} (List.replicate n tick) with
  | .ok (.active ..,_) | .ok (.joining ..,_) => true
  | _ => false

private def Winners (c : Certificate p name [] b) :=
  live c 0 27 ∧ resident c 0 28 = some 1 ∧ live c 1 28 ∧ resident c 1 29 = some 2

private instance (c : Certificate p name [] b) : Decidable (Winners c) := by unfold Winners; infer_instance

private def Claim (files : Vive.Source.Files) :=
  ∃ p, Vive.Compiler.fromFiles files = .ok p ∧
    ∃ (race : Certificate p "contest" [] ⟨29,29⟩) (split : Certificate p "scatter" [] ⟨26,25⟩),
      Winners race ∧ live split 0 24 ∧
      (∀ policy, race.outcome policy = (expected 1 "valid" 1 2).read policy) ∧
      (∀ policy, split.outcome policy = (expected 2 "sum" 1725 0).read policy)

private def prove (files : Vive.Source.Files) : Result (PLift (Claim files)) :=
  match compiled : Vive.Compiler.fromFiles files with
  | .error why => .error why
  | .ok p => do
    let race ← check p "contest" ⟨29,29⟩ (expected 1 "valid" 1 2)
    let scatter ← check p "scatter" ⟨26,25⟩ (expected 2 "sum" 1725 0)
    if h : Winners race.val ∧ live scatter.val 0 24 then
      return ⟨p,compiled,race.val,scatter.val,h.1,h.2,race.property,scatter.property⟩
    throw "unexpected contest winner or worker duration"

run_cmd
  let files ← Vive.Source.load "../../core/std/tests/sync/destinations.vive"
  discard <| IO.ofExcept (prove files)
  discard <| IO.ofExcept (ViveProofs.HostEntry.Schedules.certifyFiles files "contest" ⟨29,29⟩)

-- After a reservation of two elements succeeds, refusing a request
-- for one element consumes the only denied attempt. The retry fits.
-- Starting with one element instead leaves a realizable spinning path.
private def retry (first : Nat) := s!"pub proc main in out ok out:word err out:word
  locals buf:owner
  set out 7
  owner.new buf {first} else done
  release buf
  owner.new buf 1 else retry
  release buf
  jump done
retry:
  owner.new buf 2 else spin
  release buf
done:
  return ok
spin:
  jump spin
end"

run_cmd
  let fits ← IO.ofExcept (Vive.Compiler.fromSource (retry 2))
  discard <| IO.ofExcept (certify fits "main" [] ⟨24,24⟩)
  let maySpin ← IO.ofExcept (Vive.Compiler.fromSource (retry 1))
  if (certify maySpin "main" [] ⟨24,24⟩).isOk then
    throwError "a one-element capacity with the second attempt denied can reach the loop"
