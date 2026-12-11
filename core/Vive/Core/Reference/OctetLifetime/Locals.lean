-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Plan
import Vive.Core.Reference.Interleaving.Backing
import Vive.Core.Reference.ObjectCodec.Layout
import Vive.Core.Reference.OctetLifetime.Steady

namespace Vive.Core.Reference.OctetLifetime
open Counts
open Interleaving.Hosted (SameSlots)
variable {q : CheckedProc} {s t : Slots} {live : List Nat} {i : Nat} {v : ByteView}

/-- Count a temporary in bytes even when its descriptor counts elements. -/
def physical (q : CheckedProc) (i : Nat) (v : ByteView) : ByteView :=
  {v with length := (elements? q i).elim v.length (fun a => v.length * (a.1.element a.2).layout.size)}

def claim (q : CheckedProc) (i : Nat) : Option Value → Counts
  | some (.byteView view) => view.region.stored?.elim empty fun r => ticket r (physical q i view).length
  | _ => empty

def locals (q : CheckedProc) (s : Slots) : List Nat → Counts
  | [] => empty
  | i :: rest => add (claim q i s[i]!) (locals q s rest)

theorem locals_eq (same : ∀ i ∈ live, t[i]! = s[i]!) : locals q t live = locals q s live := by
  induction live with
  | nil => rfl
  | cons i rest ih =>
    rw [locals,locals,same i (by simp),ih (fun j member => same j (by simp [member]))]

theorem apart (unique : live.Nodup) (member : i ∈ live) :
    locals q s live = add (claim q i s[i]!) (locals q s (live.filter (· != i))) := by
  induction live with
  | nil => contradiction
  | cons j rest ih =>
    obtain ⟨outside,distinct⟩ := List.nodup_cons.mp unique
    by_cases eq : j = i
    · subst j
      have same : rest.filter (· != i) = rest :=
        List.filter_eq_self.mpr fun x hx => bne_iff_ne.mpr fun e => outside (e ▸ hx)
      simp [locals,same]
    · rcases List.mem_cons.mp member with h|found
      · exact (eq h.symm).elim
      rw [List.filter_cons,if_pos (bne_iff_ne.mpr eq),locals,locals,ih distinct found]
      funext r n; unfold add; omega

def Same (q : CheckedProc) (live : List Nat) (s t : Slots) := ∀ i ∈ watched q live, t[i]? = s[i]?

theorem Same.all (h : Same q live s t) (i : Nat) (on : i ∈ watched q live) : t[i]! = s[i]! := by
  simp only [CallInventory.value_eq_join,h i on]

theorem Same.slot (h : Same q live s t) (i : Nat) (on : i ∈ live) : t[i]! = s[i]! :=
  h.all i (by simp [watched,on])

theorem Same.parent (h : Same q live s t) (i : Nat) (on : i ∈ live) : t[source q i]! = s[source q i]! :=
  h.all _ (by simp only [watched,List.mem_append,List.mem_map]; exact .inr ⟨i,on,rfl⟩)

theorem Same.input (h : Same q live s t) : SameSlots q s t := by
  intro i seen
  have inside : i < q.decl.args.length := by
    cases entry : q.decl.args[i]? <;> simp [Interleaving.Schedule.descriptor,entry] at seen
    exact (List.getElem?_eq_some_iff.mp entry).1
  exact h i (by simp [watched,inside,seen])

theorem Same.locals (h : Same q live s t) : locals q t live = OctetLifetime.locals q s live :=
  locals_eq h.slot

def Snapshot (q : CheckedProc) (i : Nat) (parent : Value) (original : ByteArray) : Prop :=
  match elements? q i with
    | none => Contents parent original
    | some (extent,t) => ∃ n items, ElementLoan.payload extent parent = .ok (n,items) ∧
      let shape := ObjectShape.array n (extent.element t)
      original = writeObject shape ⟨Array.replicate shape.layout.size 0⟩ 0 items

/-- The full pre-edit snapshot is associated with the buffer or
    subarray still held in its original slot. The region itself can
    receive permitted writes until the lender takes it back. -/
structure Lent (q : CheckedProc) (s : Slots) (i : Nat) (view : ByteView) (parent : Value) (original : ByteArray) : Prop where
  descriptor : s[i]! = some (.byteView view)
  source : s[OctetLifetime.source q i]! = some parent
  snapshot : Snapshot q i parent original
  start : view.start = 0
  length : original.size = (physical q i view).length
  stored : ∃ r, view.region = .stored r

def Holds (q : CheckedProc) (s : Slots) (live : List Nat) :=
  ∀ i ∈ live, ∃ v parent original, Lent q s i v parent original

theorem Holds.restrict (h : Holds q s live) (sub : ∀ i ∈ rest, i ∈ live) : Holds q s rest :=
  fun i hit => h i (sub i hit)

theorem Holds.transfer (h : Holds q s live) (same : Same q live s t) : Holds q t live := by
  intro i on
  obtain ⟨v,p,b,d,r,orig,start,len,stored⟩ := h i on
  exact ⟨v,p,b,(same.slot i on).trans d,(same.parent i on).trans r,orig,start,len,stored⟩

theorem Holds.put (h : Holds q s (live.filter (· != i))) (add : Lent q s i v parent original) : Holds q s live := by
  intro j member
  by_cases eq : j = i
  · subst j; exact ⟨_,_,_,add⟩
  · exact h j (by simp [member,eq])

def Backed (m : Memory) (v : ByteView) := ∃ data, (store m).held v.region = some data ∧ data.size = v.length

theorem Backed.valid (backed : Backed m v) (origin : v.start = 0) : Interleaving.valid m v := by
  obtain ⟨data,read,eq⟩ := backed
  exact valid_held read (by omega)

theorem physical_ge : v.length ≤ (physical q i v).length := by
  unfold physical
  cases found : elements? q i with
  | none => exact Nat.le_refl _
  | some a =>
    unfold elements? at found
    have pos := (Option.filter_eq_some.mp found).2
    exact Nat.le_mul_of_pos_right _ (of_decide_eq_true pos)

theorem Lent.backed (h : Lent q s i v parent original) (inv : Inventory base m (locals q s live))
    (unique : live.Nodup) (member : i ∈ live) : Backed m (physical q i v) := by
  rw [apart unique member,h.descriptor] at inv
  obtain ⟨r,stored⟩ := h.stored
  have found : (store m).extent r = some (physical q i v).length :=
    inv.claim (by simp [add,claim,stored,ByteRegion.stored?,ticket]; omega)
  unfold Backed
  rw [show (physical q i v).region = .stored r from stored]
  exact Option.map_eq_some.mp found

end Vive.Core.Reference.OctetLifetime
