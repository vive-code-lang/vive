-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Runtime.Publication
import Vive.C.Sync.Runtime.Shares
import Vive.C.Sync.Runtime.Tokens
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Certificate

/-! The mixed parsed runtime supplies the entire task-group contract, including ready or held cell transfer, reference counts, cancellation histories and wait behavior. A static ABI profile check is sufficient for publication. This eliminates the abstract task-group service premise on runs driven by sync.c semantics. -/
namespace Vive.C.Sync.Runtime

open Core.Reference.Provider (Oracle)
open Core.Reference.Library
open TaskGroup (Store Ports)
open TaskGroup.Scheduled.Public (Contract Service)
open Core.Reference.Interleaving.CallTree (projectedOracle)
variable {s : Installed text} {oracle : Oracle σ} {map : σ → Store}

theorem Implements.ports (impl : Implements s ty oracle map) (profile : Profiles p) : Ports p oracle map key ty where
  cell c same _ := impl.cell c same
  count _ _ _ _ _ _ _ ran := impl.count ran
  abi := impl.published profile
  atomic := fun _ _ _ _ _ _ ran got => (impl.token ran got).1
  separate := fun _ _ _ _ _ _ ran got => (impl.token ran got).2

variable (l : TaskGroup.Group.Linked src p q)

theorem Implements.supply (impl : Implements s l.element oracle map) (pr : Profiles p) : TaskGroup.Group.Supply l x oracle map where
  ports _ := impl.ports pr
  create := impl.create l.creator rfl
  accepted _ _ _ _ _ ran := impl.accepted ran
  refused _ _ _ _ ran := impl.refused ran

theorem Installed.contract (s : Installed text) (pr : Profiles p) :
    Contract l x (projectedOracle (driver s e) (load l.element)) :=
  hosted_implements.supply l pr

theorem Installed.service (s : Installed text) (pr : Profiles p) (data : l.valid x.prepared) :
    Service l x (driver s e) (load l.element) :=
  (s.contract l pr).service data wait

theorem Installed.supply (s : Installed text) (pr : Profiles p) :
    TaskGroup.Group.Supply l x (serial s e).oracle (load l.element) :=
  serial_implements.supply l pr

end Vive.C.Sync.Runtime
