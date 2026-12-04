-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Pointer
import Vive.Core.Reference.Library.Collection.Linked.Laws

/-! The issued handle count is partitioned between live nodes
    and a free chain. Handles beyond that count have vacant
    entries. A failed link-first reservation may retain extra
    link words in the same owner. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
abbrev Pool := List Link
def initialFree (xs : Pool) := xs.head?.getD 0
def below (n : Nat) (xs : Pool) := ∀ x∈xs, x.toNat≤n
namespace Arena
def spare (a : Arena) (h : Link) := a.rows[slot h]?=some none
structure Vacant (a : Arena) (h : Link) : Prop where
  valid : Linked.valid h
  empty : spare a h
def pool (a : Arena) : Pool → Prop
  | [] => True
  | k::ks => a.Vacant k ∧ a.near k false=some (initialFree ks) ∧ a.pool ks
def unused (a : Arena) := ∀ i, a.top.toNat≤i → i<a.cap → a.rows[i]?=some none
structure Managed (a : Arena) (xs : List Node) (spares : Pool) : Prop where
  active : a.Represents xs
  head : a.vacant=initialFree spares
  slots : a.pool spares
  unique : spares.Nodup
  count : a.top.toNat=xs.length+spares.length
  ceiling : below a.top.toNat (ids xs++spares)
  capacity : a.cap≤limit
  within : a.top.toNat≤a.cap
  extents : a.cap*2≤a.links.size
  unused : a.unused
variable {a b : Arena} {xs : List Node} {ks : Pool}
theorem fresh (p : a.pool ks) (m : k∈ks) : a.Vacant k := by
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    cases List.mem_cons.mp m with
    | inl e => rw [e]; exact p.1
    | inr e => exact ih p.2.2 e
theorem untouched_ (p : a.pool ks) (keep : ∀ i∈ks, b.spare i ∧ b.near i false=a.near i false) : b.pool ks := by
  induction ks with
  | nil => exact True.intro
  | cons k ks ih =>
    obtain ⟨spare,near⟩ := keep k (by simp)
    exact ⟨⟨p.1.valid,spare⟩,near.trans p.2.1,ih p.2.2 (fun n v => keep n (List.mem_cons_of_mem _ v))⟩
theorem pool_write (p : a.pool ks) (pos : n≠0) (off : n∉ks) (dir v) : (a.write n dir v).pool ks := by
  apply untouched_ p
  intro i h
  have spare := fresh p h
  exact ⟨spare.empty,elsewhere _ _ _ _ _ pos spare.valid.1 (.inl (fun e => off (e ▸ h)))⟩
theorem pool_set (p : a.pool ks) (pos : n≠0) (off : n∉ks) (v) : (a.set n v).pool ks := by
  apply untouched_ p
  intro i h
  have original := fresh p h
  have diff : slot n≠slot i := fun v => off (((injective pos original.valid.1).mp v) ▸ h)
  exact ⟨by simpa [spare,set,diff] using original.empty,rfl⟩
theorem pool_directory (p : a.pool ks) (t v) : (a.directory t v).pool ks :=
  untouched_ p (fun _ m => ⟨(fresh p m).empty,rfl⟩)
theorem pool_end (p : a.pool ks) (off : n∉ks) (dir v) : (a.connectEnd n dir v).pool ks := by
  unfold connectEnd; split
  · split <;> exact untouched_ p (fun _ m => ⟨(fresh p m).empty,rfl⟩)
  · rename_i pos; exact pool_write p pos off _ _
theorem pool_connect (p : a.pool ks) (left : l∉ks) (right : r∉ks) : (a.connect l r).pool ks :=
  pool_end (pool_end p left _ _) right _ _
theorem addressable (a : Arena) (size : a.cap*2≤a.links.size) (v : valid n) (bound : slot n<a.cap) : a.Fits n := by
  refine ⟨v,?_,?_⟩ <;> simp [space,addr] <;> omega
theorem vacancy (p : a.Vacant n) : slot n<a.cap := (Array.getElem?_eq_some_iff.mp p.empty).1
theorem not_in (h : a.spare n) (c : a.chain p xs q) : n ∉ ids xs := by
  intro m
  obtain ⟨node,k,e⟩ := List.mem_map.mp m
  have present := Linked.occupied (occupied c k).2
  rw [e,h] at present
  cases present
theorem away (c : a.chain p xs q) (h : k∈ids xs) (e : a.pool ks) : k∉ks :=
  fun m => not_in (fresh e m).empty c h
theorem zero_off (p : a.pool ks) : 0∉ks := fun m => (fresh p m).valid.1 rfl
theorem first_away (c : a.chain p xs q) (e : a.pool ks) : first xs∉ks := by
  by_cases h : xs=[]
  · rw [h]; exact zero_off e
  · exact away c (first_mem h) e
theorem last_away (c : a.chain p xs q) (e : a.pool ks) : last xs∉ks := by
  by_cases h : xs=[]
  · rw [h]; exact zero_off e
  · exact away c (last_mem h) e
end Arena
structure Owned extends State where
  items : List Node
  free : Pool
  managed : arena.Managed items free
def Owned.full (x : Owned) : Full := ⟨x.toState,x.items,x.managed.active⟩
end Linked

end Vive.Core.Reference.Library.Collection
