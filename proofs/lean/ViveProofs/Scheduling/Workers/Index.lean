-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Workers
import ViveProofs.Surface.CheckedIndex

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency Vive.Surface.Concurrency.WorkerGraph

theorem indexed (m : CheckedModule) (got : (index m)[name]? = some f) :
    f ∈ m.functions ∧ f.decl.name.text = name :=
  ViveProofs.Surface.CheckedIndex.member got

end ViveProofs.Scheduling.Workers
