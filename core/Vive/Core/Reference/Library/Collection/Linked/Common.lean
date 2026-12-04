-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Append
import Vive.Core.Reference.Library.Collection.Delegate

/-! A count or reservation worker called by list transfer routines
    receives the same owner and memory as the outer operation. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Common
open Adapter
def length := Sequence.count [Code.list.ref] (Collection.length Code.rows)
def size (x : Owned) := x.toState.call #[some x.arena.loan,none] true #[some x.arena.loan,Library.word x.length.toUInt64]
theorem length_eq (x : Owned) : length.spec x.full.input=size x := by
  unfold size Owned.length; rw [←x.managed.active.count]; rfl
def size? := Delegate.lift (c:=length) size (fun x => x.full.input) length_eq
def reserve? := Delegate.lift (c:=Reserve.reserve) Reserve.spec Reserve.Request.input Reserve.exact
def init? := Delegate.lift (c:=Construction.Linked.init) Creation.spec Creation.input (fun _ => Construction.Linked.exact _)
abbrev Part (W V) := Payload W V
abbrev Slot (W V) := Symbol W (Part W V)
def atom (v : V) : Slot W V := .object (.atom v)
def view (v : V) : Slot W V := .object (.ref (.atom v))
def number (w : W) : Slot W V := .word (.ref w)
def bit (b : Bool) : Slot W V := .word (.lit (Transfer.bit b))
end Common
end Linked

end Vive.Core.Reference.Library.Collection
