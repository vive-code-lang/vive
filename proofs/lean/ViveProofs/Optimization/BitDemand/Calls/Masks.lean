-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand.Calls.Rounds
import ViveProofs.Optimization.BitDemand.Bits

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open Vive.Core.BitDemand (Inputs OutputUse)

instance : LawfulBEq Outputs where
  eq_of_beq := by
    intro a b h
    change ((a.success == b.success) && (a.refusal == b.refusal)) = true at h
    cases a; cases b; simp_all
  rfl := by
    intro a
    change ((a.success == a.success) && (a.refusal == a.refusal)) = true
    simp

def Covers (need given : Masks) := ∀ i : Nat, i < given.size → Within need[i]! given[i]!

structure Grows (a b : Masks) : Prop where
  size : a.size = b.size
  bits : Covers a b

theorem Grows.self : Grows a a := ⟨rfl,fun _ _ => .refl⟩

theorem Covers.more (h : Covers n a) (g : Grows a b) : Covers n b :=
  fun i mem => (h i (g.size ▸ mem)).trans (g.bits i mem)

theorem Grows.trans (h : Grows a b) (g : Grows b c) : Grows a c := ⟨h.size.trans g.size,h.bits.more g⟩

@[simp] theorem merge_size (a b : Masks) : (merge a b).size = a.size := by simp [merge]

theorem merge_lane (h : i < (merge a b).size) : (merge a b)[i]! = a[i]! ||| b[i]! := by
  have eq : i < a.size := by simpa using h
  rw [getElem!_pos (merge a b) i h,getElem!_pos a i eq]
  simp [merge]

theorem merge_grows (a b : Masks) : Grows a (merge a b) :=
  ⟨(merge_size ..).symm,fun _ h => by rw [merge_lane h]; exact .left⟩

theorem merge_covers (a b : Masks) : Covers b (merge a b) := fun _ h => by rw [merge_lane h]; exact .right

theorem merge_fixed (h : Covers b a) : merge a b = a := by
  apply Array.ext (merge_size a b)
  intro i inside here
  rw [←getElem!_pos (merge a b) i inside,←getElem!_pos a i here,merge_lane inside]
  have sub := h i here
  apply BitDemand.ext
  intro k _
  by_cases bit_ : bit b[i]! k
  · simp [bit_,sub.at bit_]
  · simp [bit_]

def returned (o : Outputs) (ok : Bool) := if ok then o.success else o.refusal
def requested (msg : OutputUse) (ok : Bool) := if ok then msg.onSuccess else msg.onRefusal

def added (o : Outputs) (msg : OutputUse) : Outputs :=
  ⟨merge o.success msg.onSuccess,merge o.refusal msg.onRefusal⟩

@[simp] theorem returned_added : returned (added o msg) ok = merge (returned o ok) (requested msg ok) := by cases ok <;> rfl

def Grants (r : Results) (msg : OutputUse) := ∀ ok, Covers (requested msg ok) (returned (r.get! msg.callee) ok)

def Extends (a b : Results) := ∀ name ok, Grows (returned (a.get! name) ok) (returned (b.get! name) ok)

theorem Extends.self : Extends r r := fun _ _ => .self
theorem Extends.trans (h : Extends a b) (g : Extends b c) : Extends a c := fun n ok => (h n ok).trans (g n ok)
theorem Grants.more (h : Grants a msg) (g : Extends a b) : Grants b msg := fun ok => (h ok).more (g msg.callee ok)

end ViveProofs.Optimization.BitDemand.Calls
