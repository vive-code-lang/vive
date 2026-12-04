-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Targets

/-!
# Channel histories in all active preprocessing profiles

Obtain the exact history certificate of a chosen target when
the public coverage query reports channel accounting.
-/
namespace Vive.Compiler.Service.Worker.Targets

open C.Service (Profile)
namespace Family
variable {c : Product p trusted opts}

def channelHistory (all : Family c) := Profile.all.all (fun t => (all t).channel?.isSome)

def channel (all : Family c) (t : Profile) (ok : channelHistory all) :
    Channel.Certificate c (backendFor c.unit t) :=
  (all t).channel?.get (List.all_eq_true.mp ok t t.listed)
end Family

end Vive.Compiler.Service.Worker.Targets
