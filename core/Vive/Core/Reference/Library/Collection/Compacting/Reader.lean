-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Compacting.Opening
import Vive.Core.Reference.Library.Collection.Compacting.Closing

/-! Use the opening and advance models at the declared types
    of the selected workers. The active visit provides the
    vacancy required by the infallible refill loop. -/
namespace Vive.Core.Reference.Library.Collection

namespace Compacting

namespace Reader
abbrev Visit := {x : Task // x.scan.holes>0}
def begin_ (whole clone : Bool) (x : Start) := x.spec whole clone
def visit (clone : Bool) (x : Task) := x.visit clone
def put (clone : Bool) (x : Task) := x.put clone
def refill (x : Visit) := x.val.put false
def close (clone : Bool) (x : Task) := x.close clone
def begin? (whole clone : Bool) := Delegate.lift (c:=Plan.begin_ whole clone) (begin_ whole clone) Start.env (fun s => s.exact_ whole clone)
def visit? (clone : Bool) := Delegate.lift (c:=Plan.visit clone) (visit clone) Task.env (fun s => s.visit_exact clone)
def put? (clone : Bool) := Delegate.lift (c:=Plan.put clone false) (put clone) Task.env (fun s => s.put_exact clone)
def skip? := Delegate.lift (c:=Plan.skip) Task.skip Task.env Task.skip_exact
def remove? := Delegate.lift (c:=Plan.take) Task.remove Task.env Task.remove_exact
def refill? := Reachable.certify? (Plan.put false true) (fun r : Visit => r.val.env) refill
  (fun r => r.val.put_ready r.property false true) (fun r => r.val.put_shape false)
def keep? := Reachable.certify? Plan.retain Task.env Task.keep Task.keep_exact Task.keep_shape
def replace? := Reachable.certify? Plan.replace Task.env Task.replace Task.replace_exact Task.replace_shape
variable [DecidableEq Instr]
def close? (clone : Bool) := Compacting.lift? (Plan.close clone) Task.env (close clone)
  (fun r => r.close_exact clone) (fun r => r.close_shape clone)
def last? := Compacting.lift? Plan.last Task.env Task.last Task.last_exact Task.last_shape
end Reader
end Compacting

end Vive.Core.Reference.Library.Collection
