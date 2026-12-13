-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Read.Reader

/-! Raw Core signatures for the observations and destructive
    lookups. All queries are borrowed. A successful get lends the resident. -/
namespace Vive.Core.Reference.Library.WordSet.Read

namespace Provider
open Adapter
inductive Op where | len | cap | drop | contains | get | erase | take
def borrow (t : Table) := some (.reference t.owner : Value)
def body (q : Op) (r : Request) (out : Bool) : Slots :=
  let t := some r.t.owner
  let u := some (if out then (WordSet.erase r.t r.key).owner else r.t.owner)
  let needle := some (.reference (.word r.key) : Value)
  let found := out && r.has
  match q with
  | .len => #[borrow r.t,if out then word r.t.len.toUInt64 else none]
  | .cap => #[borrow r.t,if out then word r.t.cap.toUInt64 else none]
  | .drop => #[if out then none else t]
  | .contains => #[borrow r.t,needle,if out then word (flag r.has) else none]
  | .get => #[borrow r.t,needle,if found then needle else none]
  | .erase => #[u,needle]
  | .take => #[u,needle,if found then word r.key else none]
def status : Op → Bool → Bool | .get,b | .take,b | .erase,b => b | _,_ => true
def free : Op → Bool | .drop => true | _ => false
def spec (q : Op) (r : Request) : Call :=
  ⟨body q r false,r.mem,r.policy,r.t.top,status q r.has,body q r true,if free q then r.t.dispose r.mem else r.mem⟩

def fields (q : Op) (b out : Bool) : Frame :=
  let t := (owner false).symbol
  let ref := val true (owner false)
  let keep := (owner (out && b)).symbol
  match q with
  | .len => #[ref,opts out (reg .len)]
  | .cap => #[ref,opts out (reg .cap)]
  | .drop => #[opts (!out) t]
  | .contains => #[ref,key true,opts out (lit (flag b))]
  | .get => #[ref,key true,opts (out && b) (key true)]
  | .erase => #[keep,key true]
  | .take => #[keep,key true,opts (out && b) (reg .key)]
def pattern (q : Op) (b : Bool) : Pattern Mark Part :=
  ⟨fields q b false,status q b,fields q b true,if free q then 1 else 0⟩
private theorem card (q : Op) (b) (x : Input b) : (pattern q b).eval (world b x) = spec q x.val := by
  have e : x.val.has=b := x.property
  have del := deleted b x
  simp only [spec,body,e,←del]
  cases q <;> cases b <;> rfl

def certify? (q : Op) (p : Checked) (proc : CheckedProc) : Option (Implementation (spec q) p proc) :=
  (paths p _ (pattern q) (card q)).certify? proc
end Provider

end Vive.Core.Reference.Library.WordSet.Read
