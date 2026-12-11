-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Frames

/-!
# Lifetimes of caller storage borrowed across a pthread scope

Retain the lifetime IDs of the caller and its stack, including
any automatic cells referenced by the captured arguments. Check
that every live automatic pointer denotes its original incarnation.
The worker may update values in assigned cells.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

open C.Storage (Base Location Data)

def current (w : World) : Base → Bool
  | .automatic i n _ => n > 0 && w.life[i]? == some n && i < w.cells.size
  | _ => true

private def stored (w : World) (bytes : Data) :=
  bytes.toList.all fun | .fragment addr _ => current w addr.base | _ => true

def passed (w : World) : Passing → Bool
  | .address loc | .argument (.pointer loc) => current w loc.addr.base
  | .value (.stored _ bytes) | .argument (.object _ bytes) => stored w bytes
  | _ => true

def available (w : World) : Inventory.Place → Bool
  | .cell i => i < w.cells.size && i < w.life.size
  | .row i => i < w.rows.size
  | _ => true

def valid (w : World) (f : Frame) :=
  f.refs.toList.all (fun r => current w r.2.addr.base) &&
    f.base ≤ f.endCell && f.endCell ≤ w.cells.size && f.rowBase+f.fn.privateRows ≤ w.rows.size

def Saved.validIn (s : Saved) (w : World) :=
  s.places.all (available w) && valid w s.parent.frame &&
    s.parent.callers.all (valid w ·.frame) && s.capture.all (·.args.all (passed w))

def ancestor (s : State) (h : Saved) :=
  h.owner.all fun k => (live s k).any Lease.parallel

def alive (s : State) := (paths s.1).all fun p =>
  match s.1.locate p with
  | some (.joined scope _ _) =>
    let h := Saved.ofScope s.1 p scope
    h.validIn s.2 && ancestor s h
  | _ => true

theorem holds (ok : alive s) (h : live s p = some item) :
    item.saved.validIn s.2 ∧ ancestor s item.saved ∧ item.saved.owner = owner s.1 p ∧ rent s.2 item.saved = item := by
  obtain ⟨entry,at_,key⟩ := Option.map_eq_some'.mp h
  obtain ⟨scope,_,_,where_,rfl⟩ := site at_
  have hit := List.all_eq_true.mp ok _ (includes where_)
  rw [where_] at hit
  obtain ⟨good,inside⟩ := Bool.and_eq_true_iff.mp hit
  cases key
  exact ⟨good,inside,rfl,rfl⟩

/-- A retained scope only observes the lifetime IDs of its own cells.
    Shared lifetime arrays agree without walking the caller stack. -/
def Saved.sameLife (h : Saved) (x y : Array Nat) :=
  withPtrEq x y (fun _ => h.cells.all (fun i => x[i]? == y[i]?)) (by rintro rfl; simp)

theorem rent_eq : rent w h = rent z k ↔ h = k ∧ h.sameLife w.life z.life := by
  by_cases same : h = k
  · subst k
    simp [rent,Saved.sameLife,withPtrEq,List.map_eq_map_iff]
  · simp [rent,same]

theorem Lease.stamp {saved : Saved} (same : rent w saved = rent z saved) (inside : i ∈ saved.cells) :
    w.life[i]? = z.life[i]? :=
  eq_of_beq (List.all_eq_true.mp (rent_eq.mp same).2 i inside)

theorem preserved (before : alive s) (after : alive t) (opened : live s p = some h) (held : live t p = some h)
    (inside : i ∈ h.saved.cells) : s.2.life[i]? = t.2.life[i]? :=
  Lease.stamp ((holds before opened).2.2.2.trans (holds after held).2.2.2.symm) inside

theorem valid_pointer {f : Frame} {w : World} (ok : valid w f) (p : f.at? k = some loc)
    (ptr : loc.addr.base = .automatic i life ty) : 0 < life ∧ w.life[i]? = some life ∧ i < w.cells.size := by
  simp only [valid,Bool.and_eq_true] at ok
  have hit := List.all_eq_true.mp ok.1.1.1 _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr p)
  simpa [current,ptr,and_assoc] using hit

end Vive.C.Service.Body.Scheduling.Threads
