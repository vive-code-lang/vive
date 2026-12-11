-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Frontend
import ViveProofs.Surface.HostSchemas
import ViveProofs.Surface.ProviderOutputs
import ViveProofs.Surface.ProviderResidents
import ViveProofs.Surface.Traces

namespace ViveProofs.Surface
open Vive.Core Vive.Compiler.Correspondence

/-- Interpreting selected workers from the original declarations and
    method bindings gives exactly the finite traces of their linked graph. -/
theorem selected_trace_iff (v : Selection.Validation src linked graph named root) :
    Traces v.meaning root policy oracle args m initial trace after final ↔
      Traces graph root policy oracle args m initial trace after final :=
  aligned_iff v.forward v.backward v.local_

/-- Expansion and linked Core have identical finite observations under
    a common run policy and provider oracle. This includes every prefix
    of recursive calls, every provider effect, and completed returns or
    faults. Observations erase PCs, unconditional jumps and fault sites. -/
theorem trace_iff {v : Selection.Validation src linked graph named root} (cert : Whole.Certificate catalog v) :
    Traces cert.meaning root policy oracle args m initial trace after final ↔
      Traces graph root policy oracle args m initial trace after final :=
  aligned_iff cert.forward cert.backward v.local_

/-- The whole-program query also certifies an invocation of any selected
    local helper directly. Its recursive calls still resolve in the same
    global worker tables. -/
theorem Selected.worker_traces (s : Selected input src catalog root)
    (found : s.graph.findProc? name = some q) (local_ : q.decl.nativeLeaf = none) :
    Traces s.whole.meaning name policy oracle args m initial trace after final ↔
      Traces s.graph name policy oracle args m initial trace after final := by
  obtain ⟨left, right⟩ := s.covered found
  apply aligned_iff ⟨_, left, s.whole.forward.lookup⟩ ⟨_, right, s.whole.backward.lookup⟩
  simp only [found, Option.any_some, local_, Option.isNone_none]

end ViveProofs.Surface
