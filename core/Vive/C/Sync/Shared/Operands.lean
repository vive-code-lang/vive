-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Shared.Custody
import Vive.Core.Reference.Library.SharedCell.Creation.Port
import Vive.Core.Reference.Library.Dialogue.Publication

/-! The logical raw ABI is a projection of the actual payload passed to the C provider. Creation sends its buffer, lock and close receive one, and unlock sends the replacement. Reference-count operations carry only the handle. A blocked lock leaves the caller suspended and a refusal restores the exact inputs. -/
namespace Vive.C.Sync.Shared

open Core.Reference (Value Slots Effect Memory)
open Core.Reference.Library
open SharedCell (Route)

def Op.profile : Op → Dialogue.Replies
  | .create => SharedCell.Creation.layout
  | .retain => SharedCell.Operation.retain.profile
  | .release => SharedCell.Operation.release.profile
  | .close => SharedCell.Operation.close.profile
  | .lock => (SharedCell.Operation.lock false).profile
  | .unlock => SharedCell.Operation.unlock.profile

def Op.route (ty : Core.Ty) : Op → Option Route
  | .create => some (SharedCell.Creation.route ty)
  | .retain | .release => none
  | .close => SharedCell.Operation.close.route ty
  | .lock => (SharedCell.Operation.lock false).route ty
  | .unlock => SharedCell.Operation.unlock.route ty

structure External where
  key : Option Key
  initialized : Bool
  actor : Thread
  denied : Bool
  observed : Option UInt64 := none

def Request.args : Request Value → Slots
  | .create val .. => #[some val,none]
  | .retain k | .release k => #[word k]
  | .close k _ => #[word k,none]
  | .lock k _ w _ => #[word k,word w,none]
  | .unlock k _ v => #[word k,some v]

def decode (e : External) (op : Op) (xs : Slots) : Option (Request Value) :=
  match op,xs.toList with
  | .create,[some v,none] => some (.create v e.key e.initialized)
  | .retain,[some (.word k)] => some (.retain k)
  | .release,[some (.word k)] => some (.release k)
  | .close,[some (.word k),none] => some (.close k e.observed)
  | .lock,[some (.word k),some (.word w),none] => some (.lock k e.actor w e.denied)
  | .unlock,[some (.word k),some v] => some (.unlock k e.actor v)
  | _,_ => none

theorem decoded (ok : decode e op xs = some q) : q.op = op ∧ q.args = xs := by
  unfold decode at ok
  split at ok <;> try contradiction
  all_goals cases ok; exact ⟨rfl,Array.toList_inj.mp (by symm; assumption)⟩

def Request.slot (q : Request Value) (r : Reply Value) : Slots :=
  match q,r with
  | .create ..,.id id => #[none,word id]
  | .lock k _ w _,.value value => #[word k,word w,some value]
  | .close k _,.value value => #[word k,some value]
  | .unlock k ..,.ack => #[word k,none]
  | _,_ => q.args

def Request.effect (q : Request Value) (m : Memory) (r : Reply Value) : Option Effect :=
  r.ok.map fun ok => ⟨ok,q.slot r,m⟩

def fromPublic : SharedCell.Operation → Op
  | .retain => .retain | .release => .release | .lock _ => .lock | .unlock => .unlock | .close => .close

theorem name (op : SharedCell.Operation) : (fromPublic op).symbol = op.symbol := by cases op <;> rfl
theorem profile (op : SharedCell.Operation) : (fromPublic op).profile = op.profile := by cases op <;> rfl
theorem route (op : SharedCell.Operation) : (fromPublic op).route ty = op.route ty := by cases op <;> rfl

def request (op : SharedCell.Operation) (e : External) (k : Key) (item : Value) : Request Value :=
  match op with
  | .retain => .retain k
  | .release => .release k
  | .close => .close k e.observed
  | .lock wait => .lock k e.actor (SharedCell.flag wait) e.denied
  | .unlock => .unlock k e.actor (SharedCell.full item)

theorem publicDecode (op : SharedCell.Operation) : decode e (fromPublic op) (op.raw k item false) = some (request op e k item) := by
  cases op <;> rfl

end Vive.C.Sync.Shared
