-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Machine

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Scheduler (Activation)

namespace Mask
variable {a : Activation}

export Relabel (binds)

theorem bank (ds : Mask) : Scheduler.runBank cfg (ds.leaf a) w op y n =
    (Scheduler.runBank cfg a w op y n).map ds.pair := ds.relabel.bank

theorem protocol (ds : Mask) : Scheduler.runProtocol cfg (ds.leaf a) w op y n =
    (Scheduler.runProtocol cfg a w op y n).map ds.pair := ds.relabel.protocol

end Mask

end ViveProofs.Scheduling.Admission
