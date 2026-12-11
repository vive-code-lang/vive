-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Segment
import Vive.Core.Reference.Provider.Caller

/-! An ordinary instruction segment preserves every provider continuation. -/
namespace Vive.Core.Reference.Library.Adapter
open Provider
variable {I W V : Type} {e : World I W V}

theorem Segment.runs (c : Segment e p q first m pc) (x : I) {σ : Type} {oracle : Oracle σ} {h stop mem k} :
    Execution p (e x).policy oracle (first x) [] ((e x).memory m) h stop mem k ↔
      Execution p (e x).policy oracle (site e q pc c.out x) [] ((e x).memory c.final) h stop mem k :=
  let ⟨_,_,path⟩ := c.path.span x []
  Execution.after_span path

end Vive.Core.Reference.Library.Adapter
