-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Zero
import Vive.Core.Reference.Library.PackedKey.Element.Model
import Vive.Core.Reference.Library.ByteCopy.Window.Model

/-! Validate the entire source span before requesting any storage.
    The request changes allocation counters, never the source region. -/
namespace Vive.Core.Reference.Library.PackedKey.From
structure Input where
  r : Query
  offset : UInt64
  count : UInt64
namespace Input
variable (x : Input)
def window := ByteCopy.Window.child x.r.view x.offset.toNat x.count.toNat
def valid := x.offset.toNat+x.count.toNat≤x.r.len
instance : Decidable x.valid := inferInstanceAs (Decidable (_≤_))

def request : Zero.Input := ⟨x.count,x.r.policy,x.r.mem⟩
def memory := x.request.memory
theorem regions : x.memory.regions = x.r.mem.regions ∧ x.memory.vacantRegions = x.r.mem.vacantRegions := by
  unfold memory Zero.Input.memory;split <;> unfold Zero.Input.charge Reference.request <;> split <;> exact ⟨rfl,rfl⟩

theorem backed (h : x.valid) : Bytes.Backed x.memory x.window := by
  by_cases e : x.count.toNat=0
  · left;exact e
  right
  rcases x.r.backed with empty|⟨reg,len,live⟩
  · unfold valid UTF8.Request.len at h;omega
  · unfold Interleaving.valid
    rw [x.regions.1,x.regions.2]
    refine ⟨reg,?_,live⟩
    unfold window ByteCopy.Window.child
    rw [if_neg e]
    change x.r.view.start+x.offset.toNat+x.count.toNat ≤ x.r.mem.regions[x.r.view.region]!.size
    unfold valid UTF8.Request.len at h;omega

def part (h : x.valid) : Query := ⟨x.window,x.memory,x.r.policy,x.count.toNat_lt,x.backed h⟩
theorem byte (h : x.valid) (ok : i<x.count.toNat) :
    (x.part h).data i=x.r.data (x.offset.toNat+i) := by
  change x.memory.regions[x.r.view.region]![(if x.count.toNat=0 then x.r.view.start else x.r.view.start+x.offset.toNat)+i]!
    = x.r.mem.regions[x.r.view.region]![x.r.view.start+(x.offset.toNat+i)]!
  rw [if_neg (by omega : x.count.toNat≠0)]
  rw [x.regions.1,Nat.add_assoc]

def result (h : x.valid) := (x.part h).key x.r.mem.owners
def args (v : Option Value) := #[Bytes.view x.r.view,word x.offset,word x.count,v]
def call (status : Bool) (v : Option Value) (m : Memory) : Adapter.Call :=
  ⟨x.args none,x.r.mem,x.r.policy,x.count.toNat/8,status,x.args v,m⟩

theorem sized (x : Input) (h : x.valid) : (x.result h).sized := (x.part h).sizedKey _
theorem decode (x : Input) (h : x.valid) (inside : i<x.count.toNat) :
    (x.result h).octet i=x.r.data (x.offset.toNat+i) := by
  rw [result,Query.decode _ _ inside,x.byte h inside]

end Input

def spec (x : Input) :=
  if h:x.valid then
    x.call x.request.allowed (if x.request.allowed then some (ContentKey.stored (x.result h)) else none) x.memory
  else x.call false none x.r.mem

end Vive.Core.Reference.Library.PackedKey.From
