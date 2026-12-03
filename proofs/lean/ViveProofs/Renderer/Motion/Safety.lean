-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.Source
import ViveProofs.Renderer.Profiles.Safety

/-! A prefix of the selected physical execution avoids undefined
    operations, including intermediate initialization blocks. -/
namespace ViveProofs.Renderer.Motion
open Vive.Core Native
open Vive.C.Scalar
open Vive.Compiler.Rendered.Motion (Closed Open)
open Native.ScalarC.Hosted (Supplies catalog)
open Profiles (WorkerAt choice PhysicalPrefix)
variable {h : Worker}

theorem closed_defined (c : Closed p l root) (current : WorkerAt c macros (l.toModule.symbol root) h)
    (bound : Inputs (closedWorker c) xs) (init : Groups.Initial c.proof ((closedWorker c).storage xs) args) :
    Target.call macros c.original (l.toModule.symbol root) n (h.storage xs) ≠ .undefined := by
  have safe := no_undefined (n := n) (Profiles.units c macros) current (Groups.root_resolved _) bound (Groups.defined c.proof init {} {})
  simpa only [Target.call,Profiles.active,Control.invoke,ne_eq,Control.undefined] using safe

theorem hosted_defined (c : Open p l root) (current : WorkerAt c macros (l.toModule.symbol root) h)
    (bound : Inputs (openWorker c) xs) (init : Hosted.Initial c.proof ((openWorker c).storage xs) args)
    (host : Supplies (catalog p) service)
    (ran : PhysicalPrefix (choice c macros) service (Program.start (choice c macros).definitions (l.toModule.symbol root)
      (h.storage xs) (Worker.physical (choice c macros).definitions)) st last final) : last ≠ .undefined := by
  have walk := Profiles.physical_prefix ran
  rw [←Control.initial] at walk
  have link := Profiles.units c macros
  have first := begin_ link current (Groups.root_resolved _) bound
  let proof := system (root := Vive.C.Scalar.Scoped.frame h (openWorker c)) link
  obtain ⟨_,steps,ends⟩ := Profiles.retreat proof walk (proof.inspect first)
  intro bad
  rw [bad] at ends
  cases ends
  exact Hosted.defined c.proof init host steps rfl

end ViveProofs.Renderer.Motion
