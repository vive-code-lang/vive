-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Pipeline

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency
open Effects (typeView bodyView)

/-- The annotation of resident loans happens after task admission.
    Payloads and captures depend on the nominal fields and binding sites. -/
theorem copyable_view : copyable (typeView env) = copyable env := by with_unfolding_all rfl

theorem checkViews_view :
    checkViews (typeView env) (bodyView fn) = checkViews env fn := by with_unfolding_all rfl

theorem partition_types : partition (typeView env) = partition env := by with_unfolding_all rfl

theorem partitionCaptures_types :
    partitionCaptures (typeView env) = partitionCaptures env := by with_unfolding_all rfl

end ViveProofs.Scheduling.Workers
