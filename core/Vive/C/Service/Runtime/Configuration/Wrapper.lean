-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Configuration.Policy
import Vive.C.Service.Execution

/-!
# Executing a parsed service wrapper with its process arguments

Each string represents the bytes preceding the NUL terminator
of a valid argument. The program name occupies slot zero. The
wrapper returns its configuration failure when parsing rejects
the tail, and uses the exact logical options on success.
-/
namespace Vive.C.Service.Runtime.Configuration

open Vive.Runtime.Service (RunOptions)

def command (src : Source) (mode : Bool) (prior : State) (argv : List String)
    (main : Wrapper) (environment : Bool) (worker : RunOptions → Implementation) :=
  let options := (process src mode prior argv.tail).map State.view
  main.execute options.isSome environment (worker (options.getD {}))

theorem Certificate.ran (cert : Certificate src mode) (parsed : RunOptions.parse {} flags = .ok cfg) :
    command src mode prior (argv0::flags) main env body = main.execute true env (body cfg) := by
  simp [command,cert.accepts,parsed,Except.toOption]

theorem Certificate.invalid (cert : Certificate src mode) (parsed : RunOptions.parse {} flags = .error why) :
    command src mode prior (argv0::flags) main env body = .ok .failure := by
  simp only [command,List.tail_cons,cert.accepts,parsed,Except.toOption]
  exact main.refused (.inl rfl)

end Vive.C.Service.Runtime.Configuration
