-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Configuration.Table
import Vive.C.Service.Runtime.Configuration.Flags

/-!
# Configuring the service from its actual argument parser

For any previous global state and argument vector, the native
parser accepts exactly the options accepted by the reference CLI.
The resulting flags and optional denied identity agree.
-/
namespace Vive.C.Service.Runtime.Configuration

open Vive.Runtime.Service (RunOptions)

structure Certificate (src : Source) (observe : Bool) : Type where
  program : Parser.read src observe = some Kernel.standard

def certify (src : Source) (observe : Bool) : Except String (Certificate src observe) :=
  if h : Parser.read src observe = some Kernel.standard then .ok ⟨h⟩
  else .error "unrecognized service option parser or allocation policy"

def process (src : Source) (observe : Bool) (prior : State) (flags : List String) : Option State := do
  let kernel ← Parser.read src observe
  kernel.run prior flags

theorem Certificate.accepts (cert : Certificate src mode) :
    (process src mode prior flags).map State.view = (RunOptions.parse {} flags).toOption := by
  simp only [process,cert.program]
  exact configured _ _

theorem Certificate.success (cert : Certificate src mode) :
    (∃ s, process src mode prior flags = some s ∧ s.view = cfg) ↔ RunOptions.parse {} flags = .ok cfg := by
  rw [←Option.map_eq_some',cert.accepts]
  cases RunOptions.parse {} flags <;> simp [Except.toOption]

theorem Certificate.rejects (cert : Certificate src mode) :
    process src mode prior flags = none ↔ ∃ reason, RunOptions.parse {} flags = .error reason := by
  have eq := cert.accepts (prior := prior) (flags := flags)
  cases h : process src mode prior flags <;> cases c : RunOptions.parse {} flags <;> simp_all [Except.toOption]

end Vive.C.Service.Runtime.Configuration
