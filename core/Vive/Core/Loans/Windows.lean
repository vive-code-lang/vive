-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallAccess
import Vive.Core.Loans.Search

/-! A window can retain a region owned by a field of an incoming edit.
    Only the original physical field homes identify that storage. -/
namespace Vive.Core

structure WindowHomes where
  ty : Nat → Ty
  home : Nat → Option (Nat × Nat)
  owner : Ty → Bool

namespace WindowHomes

def ofSlots (slot : Nat → Slot) (records : List Record) : WindowHomes :=
  ⟨fun i => (slot i).ty, fun i => (slot i).placeHome, fun ty => ty.isWindowOwner (findDecl? records Record.name)⟩

def beneath (h : WindowHomes) (root i : Nat) : Bool :=
  match h.home i with
  | some (p,_) => if p < i then p == root || h.beneath root p else false
  | none => false
termination_by i

/-- Traversal may cross a shared storage edge only at an octet projection. -/
def sharedStep : Ty → Bool
  | .ref _ | .slice _ => true
  | ty => ty.readsOctets

/-- A non-octet window can continue through other windows. A projection
    from shared storage must keep its immutable octets. -/
def sharedPath (h : WindowHomes) (s : Array SlotState) (i : Nat) :=
  let t := h.ty i
  sharedStep t || (t.isWindow && (CoveredBy.Search.parentsOf s i).all fun p => (h.ty p).isWindow)

/-- Only windows can carry the allocation. A reference into inline storage
    also depends on the owner, but its storage loan expires in this frame. -/
def via (h : WindowHomes) (window : Bool) (roots : List Nat) (s : Array SlotState) : Nat → Bool :=
  if window && roots.any (fun i => h.ty i matches .named ..) then
    fun i => (h.ty i).isWindow
  else if window && roots.any (fun i => (h.ty i).storedByteRoot) then
    h.sharedPath s
  else fun i => (h.ty i).isLoan

def lenders (h : WindowHomes) (window : Bool) (roots : List Nat) (size : Nat) : List Nat :=
  if window then
    match roots with
    | [root] => if h.owner (h.ty root) then
        root :: (List.range size).filter fun i => h.beneath root i && h.owner (h.ty i)
      else roots
    | _ => roots
  else roots

abbrev Covers (h : WindowHomes) (window : Bool) (s : Array SlotState) (roots : List Nat) (i : Nat) :=
  CoveredBy (h.via window roots s) s (h.lenders window roots s.size) i

/-- Look for physical subowners only if the direct descriptor path fails. -/
def accepts (h : WindowHomes) (window : Bool) (s : Array SlotState) (roots : List Nat) (i : Nat) : Bool :=
  let step := h.via window roots s
  if CoveredBy.accepts step s roots i then true
  else window && CoveredBy.accepts step s (h.lenders window roots s.size) i

end WindowHomes
end Vive.Core
