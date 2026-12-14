-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Runs.Model
import Vive.Core.Reference.Library.Body

/-! Dropping an entire ring visits live cells in descending physical order.
    The first run is above the second, so it is settled first. -/
namespace Vive.Core.Reference.Library.WordDeque.Transfer.Drop
open Vive.Core Reference Library WordDeque
variable (v : Ring Value)

private def pad (xs : List Value) (n : Nat) :=
  (xs.take n).map some ++ List.replicate (n-xs.length) none

@[simp] private theorem size_pad (xs : List Value) (n : Nat) : (pad xs n).length=n := by
  unfold pad
  simp only [List.length_append,List.length_map,List.length_take,List.length_replicate]
  omega

private theorem at_pad {xs : List Value} {n i : Nat} (hi : i<n) :
    (pad xs n)[i]'(by simpa using hi)=xs[i]? := by
  by_cases hx : i<xs.length
  · simp [pad,List.getElem_append,hx,show i<min n xs.length by omega]
  · simp [pad,List.getElem_append,getElem?_neg xs i hx,show ¬i<min n xs.length by omega]

private theorem cells (valid : v.Valid) :
    v.image.cells.toList=pad (v.items.drop (Runs.space v)) v.head ++ pad v.items (Runs.space v) := by
  have head : v.head ≤ v.cap := by rcases valid.head with h | ⟨h,_⟩ <;> omega
  unfold Runs.space
  apply List.ext_getElem
  · simp [Ring.image]; omega
  intro i a b
  have hi : i<v.cap := by simpa [Ring.image] using a
  have val : (v.image.cells.toList)[i]=v.items[v.offset i]? := by
    rw [Array.getElem_toList,Image.atIndex v.image i hi]
    change (v.items[v.offset i]?).map id = _
    rw [Option.map_id]; rfl
  rw [val,List.getElem_append]
  simp only [size_pad]
  unfold Ring.offset Cycle.distance
  by_cases before : i < v.head
  · rw [dif_pos before,at_pad before,List.getElem?_drop,if_neg (by omega : ¬v.head≤i)]
    congr 1; omega
  · have after : i-v.head < v.cap-v.head := by omega
    rw [dif_neg before,at_pad after,if_pos (by omega : v.head≤i)]

private def dispose (cell : Option Value) (m : Memory) :=
  match _selected : cell with | none => m | some x => Reference.release x m

private theorem fold (xs : List Value) (n : Nat) (m : Memory) :
    (pad xs n).foldr dispose m = (xs.take n).foldr Reference.release m := by
  have skip (k : Nat) : (List.replicate k none).foldr dispose m = m := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.foldr_cons,ih]; rfl
  rw [pad,List.foldr_append,skip,List.foldr_map]
  rfl

def order := (v.items.take (Runs.space v)).reverse ++ (v.items.drop (Runs.space v)).reverse

theorem visits_all : (order v).Perm v.items := by
  have h := (List.reverse_perm (v.items.take (Runs.space v))).append
    (List.reverse_perm (v.items.drop (Runs.space v)))
  simpa [order] using h

def final (r : Request Value) :=
  Resident.settle (order r.deq) {r.mem with held:=r.mem.held-r.deq.cap}

theorem release (r : Request Value) : Reference.release r.deq.owner r.mem = final r := by
  have enough : (r.deq.items.drop (Runs.space r.deq)).length ≤ r.deq.head := by
    have bound := r.valid.bound
    simp only [Ring.len] at bound
    simp only [List.length_drop,Runs.space]; omega
  simp only [Ring.owner,Reference.release,List.foldr_cons,List.foldr_nil]
  rw [Image.storage,Reference.release,←Array.foldr_toList,Image.size]
  change r.deq.image.cells.toList.foldr dispose _ = _
  rw [cells _ r.valid,List.foldr_append,fold,fold,List.take_of_length_le enough]
  simp only [final,order,Resident.settle,List.foldl_append,List.foldl_reverse]
  rfl

def spec (r : Request Value) : Adapter.Call :=
  ⟨#[some r.deq.owner],r.mem,r.policy,0,true,#[none],final r⟩

private def code : List Instr := [.step (.drop 0) 1 1,.ret true]
private def cost : Adapter.Cost := ⟨2,0⟩

private theorem executes (b : Body q code 0) (r : Request Value) :
    (spec r).runs p q (cost.bound (spec r).units) := by
  change Returns p r.policy 2 (Machine.frame q #[some r.deq.owner]) r.mem true #[none] (final r)
  rw [Machine.frame,entry_vacant_locals b.vacant]
  have free : runOp r.policy #[some r.deq.owner] r.mem (.drop 0) = .ok ⟨true,#[none],final r⟩ := by
    rw [←release]; rfl
  exact ⟨_,(step (b.site 0) free).trans (ret (b.site 1)),rfl⟩

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation spec p q) := do
  return ⟨cost,executes (←body? q code 0).down⟩

end Vive.Core.Reference.Library.WordDeque.Transfer.Drop
