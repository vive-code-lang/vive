-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.IndexedRows
import Vive.Core.Optimize.Elision.Flow

namespace Vive.Core.IndexedRows
open Optimizer Optimizer.Elision

def Plan.verify (r : Plan) (s : Loops.Spine p) : Option (PLift (r.Checked s)) := do
  let hints := Std.HashMap.ofList [(s.head,(r.needs.map (·.stride)).eraseDups)]
  let c ← establish p .opaque (r.scope s) hints (r.reads ++ r.tests).toArray
    (fun ins => ((Access.atInstr ins).map Form.fits).orElse fun _ => predicate ins)
  if ok : r.Covers s c then return ⟨c,ok⟩
  none

end Vive.Core.IndexedRows
