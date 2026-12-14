-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorSplice.Model

/-! The splice reserves only the excess of the replacement length over
    the removed length. Either backing can hold the displaced residents. -/
namespace Vive.Core.Reference.Library.VectorSplice
open Collection
open Collection.Dense

structure Input extends Append.Request where
  first : UInt64
  stop : UInt64

namespace Input

abbrev valid (x : Input) := x.first.toNat ≤ x.stop.toNat ∧ x.stop.toNat ≤ x.dst.len
def width (x : Input) := x.stop.toNat - x.first.toNat
def surplus (x : Input) := x.src.len - x.width
def reserve (x : Input) : Capacity.Request .vector :=
  ⟨x.dst,x.dest,x.surplus.toUInt64,x.policy,x.mem⟩
def allocation (x : Input) : Capacity.Result_ :=
  if x.src.len ≤ x.width then ⟨true,x.dst.cap,x.mem⟩ else Capacity.result x.reserve Append.mode

def region (x : Input) : Rearrange.Input :=
  ⟨x.allocation.cap,x.dst.items.toList,sized x.dest,x.first,x.stop,x.allocation.mem,x.policy⟩
def leading (x : Input) := x.dst.items.toList.take x.first.toNat
def trailing (x : Input) := x.dst.items.toList.drop x.stop.toNat
def removed (x : Input) := VectorDrain.selected x.region
def wanted (x : Input) : Buffer :=
  ⟨x.allocation.cap,(x.leading ++ x.src.items.toList ++ x.trailing).toArray⟩

abbrev deferred (x : Input) := x.stop.toNat = x.dst.len ∨ x.width = 0 ∨ x.src.len < x.width
def staged (x : Input) : Window := ⟨VectorDrain.cursor x.region,x.src,x.first,1⟩
def installed (x : Input) : Window := ⟨⟨#[],0,x.removed⟩,x.wanted,0,0⟩
def session (x : Input) : Request :=
  if x.deferred then ⟨x.allocation.cap,x.staged,x.allocation.mem,x.policy⟩
  else ⟨x.src.cap,x.installed,x.allocation.mem,x.policy⟩

def args (x : Input) := #[owned x.dst,word x.first,word x.stop,owned x.src,none]
def out (x : Input) (cap : Nat) (w : Window) :=
  #[none,word x.first,word x.stop,none,some (w.wrap cap)]

variable (x : Input)

theorem lengths (h : x.valid) :
    x.leading.length = x.first.toNat ∧ x.removed.length = x.width ∧
    x.trailing.length = x.dst.len - x.stop.toNat := by
  exact ⟨by simp only [leading,List.length_take];exact Nat.min_eq_left (Nat.le_trans h.1 h.2),
    Rearrange.width _ h.2,List.length_drop⟩

theorem capacity (got : x.allocation.ok) : x.dst.len+x.surplus ≤ x.allocation.cap ∧ x.allocation.cap ≤ limit := by
  by_cases no : x.src.len ≤ x.width
  · simpa [allocation,no,surplus,Nat.sub_eq_zero_of_le no] using x.dest
  simp only [allocation,no,↓reduceIte] at got ⊢
  obtain ⟨cap,bound⟩ := Capacity.granted x.reserve got
  rw [cap]
  have room := Capacity.enough x.reserve false
  have fit : x.surplus < UInt64.size := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (sized x.source)
  change x.dst.len+x.surplus.toUInt64.toNat ≤ _ at room
  rw [UInt64.toNat_ofNat_of_lt' fit] at room
  exact ⟨room,bound⟩

theorem denied (no : x.allocation.ok=false) :
    x.allocation.cap=x.dst.cap ∧
    x.allocation.mem={x.mem with
      attempts:=x.mem.attempts + (if Capacity.next x.reserve Append.mode ≤ limit then 1 else 0)} := by
  unfold allocation at no ⊢
  split at no <;> rename_i enough
  · contradiction
  · rw [if_neg enough];exact Capacity.denied x.reserve no

theorem admitted (h : x.valid) (got : x.allocation.ok) : Valid x.wanted := by
  obtain ⟨pre,_,post⟩ := x.lengths h
  obtain ⟨room,cap⟩ := x.capacity got
  refine ⟨?_,cap⟩
  change (x.leading ++ x.src.items.toList ++ x.trailing).length ≤ x.allocation.cap
  rw [List.length_append,List.length_append,pre,post]
  change x.first.toNat+x.src.len+(x.dst.len-x.stop.toNat) ≤ x.allocation.cap
  dsimp only [surplus,width] at room
  obtain ⟨lo,hi⟩ := h
  omega

/-- At either physical location, the cursor exposes precisely the selected
    interval. Finishing returns the requested contents and frees the donor. -/
theorem prepared (h : x.valid) (got : x.allocation.ok) :
    let r := x.session
    Ready r.cap r.value ∧ r.value.removed.unread = x.removed ∧
      r.value.result r.cap = x.wanted ∧
      ∀ m, r.value.free r.cap m = {m with held:=m.held-x.src.cap} := by
  have ok := x.admitted h got
  dsimp only [session]
  split
  · have left := (x.lengths h).1
    have room := ok.1
    change (x.leading ++ x.src.items.toList ++ x.trailing).length ≤ x.allocation.cap at room
    rw [List.length_append,List.length_append] at room
    refine ⟨⟨x.source,by simp [staged],?_⟩,?_,?_,fun _ => rfl⟩
    · intro _
      change x.first.toNat ≤ (x.leading ++ x.trailing).length ∧
        (x.leading ++ x.trailing).length+x.src.items.toList.length ≤ x.allocation.cap ∧ _
      rw [List.length_append]
      exact ⟨by omega,by omega,ok.2⟩
    · exact Core.Compaction.unread_mk ..
    · change Capacity.State.mk x.allocation.cap
        ((x.leading ++ x.trailing).take x.first.toNat ++ x.src.items.toList ++
         (x.leading ++ x.trailing).drop x.first.toNat).toArray = _
      rw [←left,List.take_left,List.drop_left]
      rfl
  · exact ⟨⟨ok,fun _ => rfl,fun no => False.elim (no rfl)⟩,Core.Compaction.unread_mk ..,rfl,fun _ => rfl⟩

end Input

def begin_ (x : Input) : Adapter.Call :=
  let ok := decide x.valid && x.allocation.ok
  let r := x.session
  ⟨x.args,x.mem,x.policy,x.dst.len+x.src.len,ok,if ok then x.out r.cap r.value else x.args,
    if x.valid then x.allocation.mem else x.mem⟩

end Vive.Core.Reference.Library.VectorSplice
