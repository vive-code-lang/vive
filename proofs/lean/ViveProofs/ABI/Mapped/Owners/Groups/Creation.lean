-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Groups.Frames
import ViveProofs.ABI.Mapped.Owners.Creation

/-! Allocation and its refusal in a suspended worker group.
The initial value of a granted array comes from calloc or
from the ordered, already available compound literal. -/
namespace ViveProofs.ABI.Mapped.Owners.Groups

open Vive.Core Native.MappedC
open Native.MappedC.Bodies (Context Inventory Key Row Valid inputs results emit erase hasWord)
open Native.MappedC.Owners.Groups
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Operation Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep Stack Path)

variable {u : Inventory} {key : Key} {g : Group u key} {w : Context}
variable {space : Space} {policy : RunPolicy} {alloc : Allocator} {pc : Nat}
variable {slots : Slots} {mem : Memory} {cells : Cells} {l : Ledger}
variable {ks : List Continuation} {cs : List Body.Saved}

private theorem initialized (id : Nat) (n : UInt64) :
    Rep u.schema space mem .fullOwner
      (some (.owner (Vive.C.Mapped.Owners.fresh .zeroed id n.toNat)))
      (some (.owner id (Array.replicate n.toNat 0))) := by
  have q : Rep u.schema space mem .fullOwner
      (some (.owner ⟨some id,(Array.replicate n.toNat (0 : UInt64)).map some⟩))
      (some (.owner id (Array.replicate n.toNat 0))) := .fullOwner (by simp)
  simpa [Vive.C.Mapped.Owners.fresh] using q

variable (c : Current g space policy w pc slots ks mem cells cs l)
include c

private theorem introduces {kind : Vive.C.Mapped.Owners.Hook} (site : w.proc.code[pc]? = some (.step op y n))
    (fetch : w.worker.fetch (Vive.C.label pc) = some (.owner native)) (writes : native.destination = d)
    (dest : creates w pc d y n)
    (response : Created l mem cells slots kind size d (Vive.C.label y) (Vive.C.label n)
      (fun b v => Rep u.schema space mem .fullOwner (some (.owner b)) (some v))
      (runOp policy slots mem op) (native.execute .specified alloc l cells)) :
    Progress g space policy alloc w pc slots ks mem cells cs l := by
  obtain ⟨⟨dst,yes⟩,no⟩ := dest
  cases response with
  | refused cost raw actual =>
    exact advance (dst := n) c site raw rfl (movedOwner fetch actual) no.1 rfl (.refl _ _)
      (transport (Holds.restrict c.held no.2) cost.regions) cost.regions cost.paired
  | @issued _ mid _ _ cost raw actual stored =>
    have inside : d < slots.size := c.size ▸ dst.1
    subst d
    exact advance (dst := y) c site raw rfl (movedOwner fetch actual) yes.1 (by simp) (kept fetch)
      (transport (other := grant true mid) (Holds.restrict (Holds.overwrite c.held inside stored) yes.2) cost.regions)
      cost.regions cost.paired

theorem allocate (site : w.proc.code[pc]? = some (.step (.alloc d x) y n))
    (fetch : w.worker.fetch (Vive.C.label pc) =
      some (.owner (.allocate {flavor := .zeroed} d x (Vive.C.label y) (Vive.C.label n))))
    (ready : hasWord (w.row pc) x) (ok : creates w pc d y n)
    (sync : Needed policy alloc l cells (w.worker.fetch (Vive.C.label pc))) :
    Progress g space policy alloc w pc slots ks mem cells cs l := by
  obtain ⟨n,actual,logical⟩ := Holds.wordAt c.held ready
  rw [fetch] at sync
  exact introduces c site fetch rfl ok (zeroes c.paired (by simp [Vive.C.Mapped.Owners.Setup.valid])
    actual logical (sync n actual) (fun id => initialized id n))

theorem fromWords (site : w.proc.code[pc]? = some (.step (.fromWords d xs) y n))
    (fetch : w.worker.fetch (Vive.C.label pc) = some (.owner (.fromWords d xs (Vive.C.label y) (Vive.C.label n))))
    (live : ∀ x ∈ xs, hasWord (w.row pc) x) (fit : xs.length.toUInt64.toNat = xs.length)
    (ok : creates w pc d y n) (sync : Needed policy alloc l cells (w.worker.fetch (Vive.C.label pc))) :
    Progress g space policy alloc w pc slots ks mem cells cs l := by
  rw [fetch] at sync
  exact introduces c site fetch rfl ok (supply c.paired c.held xs live fit sync
    (fun data len _ => .fullOwner (by rw [len]; exact fit)))

end ViveProofs.ABI.Mapped.Owners.Groups
