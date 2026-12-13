-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeKeys.Member

namespace ViveProofs.Libraries.Authored.Catalog.DequeSearch
open Vive.Core DequeKeys
variable (rs : List Record) (ty : Ty)

private def input := "A valid circular deque and a query with the declared structural key"
private def frame := "Retains both shared inputs and preserves memory"
def membership : Keyed.Model Query := fun _ r => Keyed.decides r.policy r.mem r.args (Member.found r)
def member := Keyed.make (rs := rs) (ty := ty) "DequeKeys.Member.found" input
  "Returns 1 exactly when the key stream of a logical resident equals the query" "total" frame membership fun p q => do
    let g ← Member.inspect rs p q ty
    return Keyed.worker g.search.witness.declared (Member.run g)

def registry : Registry
  | "deque_contains",[ty] => some (member rs ty)
  | _,_ => none

end ViveProofs.Libraries.Authored.Catalog.DequeSearch
