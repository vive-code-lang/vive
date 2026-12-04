-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Targets

/-!
# Pthread handle lifetimes in all active preprocessing profiles

Obtain the exact history certificate of a chosen target when
the public coverage query reports pthread lifetime accounting.
-/
namespace Vive.Compiler.Service.Worker.Targets

open C.Service (Profile)
namespace Family
variable {c : Product p trusted opts}

def pthreadLifetime (all : Family c) := Profile.all.all (fun t => (all t).threads?.isSome)

def threads (all : Family c) (t : Profile) (ok : pthreadLifetime all) :
    Threads.Certificate c (backendFor c.unit t) :=
  (all t).threads?.get (List.all_eq_true.mp ok t t.listed)
end Family

end Vive.Compiler.Service.Worker.Targets
