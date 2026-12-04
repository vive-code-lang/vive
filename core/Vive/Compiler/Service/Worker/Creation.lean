-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Schedules
import Vive.Compiler.Service.Worker.Outcomes.Admission

/-!
# Available guarantees for pthread creation

A solo certificate transports the full worker observation to
arbitrary startup decisions. A joining run can have a single
report across all starts, or the set of reports selected by
source admission. The stock comparison can assume successful
creation when no stronger certificate was obtained.
-/
namespace Vive.Compiler.Service.Worker

inductive Startup where
  | solo
  | independent
  | admission
  | assumed
  deriving DecidableEq, Repr

def Startup.name : Startup → String
  | .solo => "solo"
  | .independent => "independent"
  | .admission => "admission"
  | .assumed => "assumed"

def Startup.Evidence (kind : Startup) (c : Product p trusted opts) (m : Backend) (profile : C.Service.Body.Scheduling.Profile) :=
  match kind with
  | .solo => Certificate c (C.Service.Body.Scheduling.soloAt profile.granularity) m
  | .independent => Schedules.Independent c m profile
  | .admission => Outcomes.ByAdmission c m profile
  | .assumed => Unit

structure Creation (c : Product p trusted opts) (m : Backend) (profile : C.Service.Body.Scheduling.Profile) where
  kind : Startup
  certificate : kind.Evidence c m profile

end Vive.Compiler.Service.Worker
