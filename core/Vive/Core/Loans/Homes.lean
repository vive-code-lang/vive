-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallAccess
import Vive.Core.Loans

/-! A window can retain a region owned by a field of an incoming edit.
    Only the original physical field homes identify that storage. -/
namespace Vive.Core

structure WindowHomes where
  ty : Nat → Ty
  home : Nat → Option (Nat × Nat)
  owner : Ty → Bool

namespace WindowHomes

def ofSlots (slot : Nat → Slot) (records : List Record) : WindowHomes :=
  ⟨fun i => (slot i).ty, fun i => (slot i).placeHome, fun ty => ty.isWindowOwner records⟩

def beneath (h : WindowHomes) (root i : Nat) : Bool :=
  match h.home i with
  | some (p,_) => if p < i then p == root || h.beneath root p else false
  | none => false
termination_by i

/-- Traversal may cross a shared storage edge only at an octet projection. -/
def sharedStep (ty : Ty) := ty matches .ref _ | .slice _ | .bytes | .view false .octet

/-- Only windows can carry the allocation. A reference into inline storage
    also depends on the owner, but its storage loan expires in this frame. -/
def via (h : WindowHomes) (window : Bool) (roots : List Nat) : Nat → Bool :=
  if window && roots.any (fun i => h.ty i matches .named ..) then
    fun i => (h.ty i).isWindow
  else if window && roots.any (fun i => (h.ty i).storedByteRoot) then
    -- Other typed views can pass through a materialized element loan.
    fun i => sharedStep (h.ty i)
  else fun i => (h.ty i).isLoan

def lenders (h : WindowHomes) (window : Bool) (roots : List Nat) (size : Nat) : List Nat :=
  if window then
    match roots with
    | [root] => if h.owner (h.ty root) then
        root :: (List.range size).filter fun i => h.beneath root i && h.owner (h.ty i)
      else roots
    | _ => roots
  else roots

theorem named (h : WindowHomes) (mem : i ∈ roots) : i ∈ h.lenders window roots size := by
  unfold lenders
  split <;> try assumption
  split <;> try assumption
  split <;> simp_all

theorem field {h : WindowHomes} (mem : i ∈ h.lenders window roots size) (other : i ∉ roots) :
    window ∧ ∃ root, roots = [root] ∧ h.owner (h.ty root) ∧ h.owner (h.ty i) ∧ h.beneath root i := by
  unfold lenders at mem
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  split at mem <;> simp_all

abbrev Covers (h : WindowHomes) (window : Bool) (s : Array SlotState) (roots : List Nat) (i : Nat) :=
  CoveredBy (h.via window roots) s (h.lenders window roots s.size) i

/-- Look for physical subowners only if the direct descriptor path fails. -/
def accepts (h : WindowHomes) (window : Bool) (s : Array SlotState) (roots : List Nat) (i : Nat) : Bool :=
  let step := h.via window roots
  if CoveredBy.accepts step s roots i then true
  else window && CoveredBy.accepts step s (h.lenders window roots s.size) i

theorem accepts_sound {h : WindowHomes} (ok : h.accepts window s roots i) : Covers h window s roots i := by
  unfold accepts at ok
  dsimp only at ok
  split at ok
  · rename_i direct
    have path := CoveredBy.accepts_sound direct
    clear direct ok
    induction path with
    | named mem => exact .named (h.named mem)
    | projection loan at_ _ ih => exact .projection loan at_ ih
    | choices loan at_ _ ih => exact .choices loan at_ ih
  exact CoveredBy.accepts_sound (Bool.and_eq_true_iff.mp ok).2

end WindowHomes
end Vive.Core
