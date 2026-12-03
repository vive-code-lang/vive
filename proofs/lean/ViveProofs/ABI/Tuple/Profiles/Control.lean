-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Profiles.Publication
import ViveProofs.Renderer.Control.Program

/-! The physical call resolves the wrapper's symbol in the unit.
    Renaming internal labels preserves every completed invocation. -/
namespace ViveProofs.ABI.Tuple.Profiles
open Vive.C.Scalar
open Vive.C.Scalar.Control (normalized)
open Renderer.Control (logical)
variable {a : TupleAdapter} {w : Worker}

private theorem mapped (w : Worker) (ds : List String) (xs : List Int) (n : Nat) :
    machine ds (normalized w) xs (Worker.resolve ds) n = logical (machine ds w xs (Worker.physical ds) n) := by
  unfold machine
  rw [Renderer.Control.cells,Renderer.Control.entrance]
  exact Renderer.Control.program ds n (.running w ⟨w.entry,w.storage xs⟩ []) _

private theorem renames (w : Worker) (ds : List String) (xs : List Int) :
    Relation id (machine ds w xs (Worker.physical ds)) (machine ds (normalized w) xs (Worker.resolve ds)) := by
  constructor
  · intro b out
    simp only [mapped,Renderer.Control.returned,id_eq]
    simp
  · intro ok n bad
    apply ok n
    rw [mapped,bad]; rfl

theorem physical (wrap : ds.getLast? = some text) (read : Parser.Tuple.parse text = some a)
    (named : Worker.resolve ds a.target = some w) (calls : a.Calls w) :
    Agreement (tupleCall ds xs dst caller) (fun n => a.invoke w xs dst caller n ds) := by
  rw [Renderer.Control.resolved] at named
  obtain ⟨p,hot,rfl⟩ := Option.map_eq_some'.mp named
  have hp : a.Calls p := by simpa [TupleAdapter.Calls] using calls
  have result := invoke (dst := dst) (caller := caller) hp calls (renames p ds xs) (fun _ => rfl)
  change Agreement (fun n => tupleCall ds xs dst caller n) _
  simpa only [tupleCall,wrap,Option.bind,read,hot] using result

end ViveProofs.ABI.Tuple.Profiles
