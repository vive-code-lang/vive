-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Scalar

/-! A demand describes a storage creation or capacity change. The
    allocation policy sees the required additional amount. Relocating
    a shrunken buffer releases the old storage after successful payment. -/
namespace Vive.Core.Reference.Library.Collection

inductive Kind where | buffer | sparse | owner
  deriving DecidableEq
def Kind.fresh (n id : Nat) : Kind → Value
  | .buffer => .buffer n #[]
  | .sparse => .indexed 0 (Array.replicate n none)
  | .owner => .owner id (Array.replicate n 0)

inductive Demand where
  | fresh (kind : Kind) (size : Scalar)
  | grow (src : Source) (size : Scalar)
  | shrink (src : Source) (floor : Scalar)
  deriving DecidableEq

namespace Demand
def alloc (r : Input) : Demand → Nat
  | .fresh _ n => index r n
  | .grow s n => index r n-s.cap r
  | .shrink s n => let cap := max (s.len r) (index r n); if s.cap r≤cap then 0 else cap
def relinquish (r : Input) : Demand → Nat
  | .shrink s n => if s.cap r≤max (s.len r) (index r n) then 0 else s.cap r
  | _ => 0
def creates : Demand → Nat | .fresh .owner _ => 1 | _ => 0
def stamp (d : Demand) (granted : Bool) := if granted then d.creates else 0
def ask (d : Demand) (r : Input) (m : Memory) := Reference.request r.policy m (d.alloc r)
def paid (d : Demand) (r : Input) (m : Memory) (granted : Bool) :=
  let next := (d.ask r m).2
  if granted then {next with owners:=next.owners+d.creates,held:=next.held-d.relinquish r} else next

def extend {kind : Form} (d : Store kind) (target : Nat) : Value :=
    match kind,d with
    | .buffer,(_,values) => .buffer target values
    | .octetBuffer,(_,values) => .buffer target values.val
    | .sparse,rows => .indexed (Store.count rows) (IndexedBuffer.extend rows target none)
    | .owner,(id,data) => .owner id (IndexedBuffer.extend data target 0)
    | _,data => Store.raw data
def grown {kind : Form} (d : Store kind) (target : Nat) :=
  if target≤Store.cap d then Store.raw d else extend d target
def trimmed {kind : Form} (d : Store kind) (floor : Nat) : Value :=
  match kind,d with
  | .buffer,(cap,values) => .buffer (min cap (max values.size floor)) values
  | .octetBuffer,(cap,values) => .buffer (min cap (max values.val.size floor)) values.val
  | _,data => Store.raw data
def build (r : Input) (id : Nat) : Demand → Value
  | .fresh kind n => kind.fresh (index r n) id
  | .grow s n => grown (r.store s) (index r n)
  | .shrink s n => trimmed (r.store s) (index r n)
end Demand

end Vive.Core.Reference.Library.Collection
