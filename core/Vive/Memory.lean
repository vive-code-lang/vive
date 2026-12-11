-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Memory.Placement
import Vive.Memory.Trace

/-! The complete memory model. `Spans` proves properties of relative cell
    ranges and loans. `Placement` maps cells to physical bytes. `Events` and
    `Trace` cover individual accesses and checked structured forks. -/
