-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Find
import Vive.Core.Reference.Library.OwnerKey.Hash

/-! Equal contents route to the same bucket. Resolving a query to
    the resident identity preserves the predecessor and slot index. -/
namespace Vive.Core.Reference.Library.OwnerSet
open ContentKey
variable {K : Type} [ContentKey K] [Inhabited K]
open Adapter

instance : Inhabited OwnerKey.Key := ⟨⟨0,#[],by decide⟩⟩
instance : Inhabited PackedKey.Key := ⟨⟨default,0⟩⟩

instance : WordSet.Key K where
  value := stored
  digest := digest
  work := units

instance [Operations K] [DecidableEq Instr] : WordSet.Hash.Select K where
  read? p q := do
    let c ← OwnerKey.Hash.certify? (K:=K) p q
    return ⟨c.cost,fun x => c.executes ⟨x.w,x.policy,x.m⟩⟩

abbrev Table (K := OwnerKey.Key) [ContentKey K] [Inhabited K] := WordSet.Table K
namespace Table
def lookup (t : Table K) (k : K) := t.items.find? (fun x => same x k)
def selected (t : Table K) (k : K) := (t.lookup k).getD k

structure Valid (t : Table K) : Prop where
  full : WordSet.Table.Valid t
  distinct : ∀ {x y : K}, x∈t.items → y∈t.items → same x y → x=y

variable {t : Table K} {k x : K}
theorem selection (t : Table K) (k : K) : same (t.selected k) k := by
  unfold selected
  cases h : t.lookup k with
  | none => exact decide_eq_true rfl
  | some x => exact List.find?_some (p:=fun z : K => same z k) h

theorem Valid.hits (v : t.Valid) : t.lookup k=some x ↔ x∈t.items ∧ same x k := by
  constructor
  · exact fun h => ⟨List.mem_of_find?_eq_some h,List.find?_some (p:=fun z : K => same z k) h⟩
  · rintro ⟨mem,yes⟩
    cases h : t.lookup k with
    | none => exact (List.find?_eq_none.mp h x mem yes).elim
    | some y =>
      have other : same y k := List.find?_some (p:=fun z : K => same z k) h
      rw [v.distinct (List.mem_of_find?_eq_some h) mem (same_of_match other yes)]

theorem Valid.selected_iff (v : t.Valid) (live : x∈t.items) :
    same x k ↔ x=t.selected k := by
  constructor
  · intro yes
    have h := v.hits.mpr ⟨live,yes⟩
    simp [selected,h]
  · intro e;rw [e];exact t.selection k
theorem fresh (t : Table K) (k : K) (h : t.selected k∉t.items) : t.selected k=k := by
  cases e : t.lookup k with
  | none => simp [selected,e]
  | some x =>
    have live : x∈t.items := List.mem_of_find?_eq_some e
    exact (h (by simpa [selected,e] using live)).elim

instance : WordSet.QueryKey K where
  valid := Valid
  full := Valid.full
  same := ContentKey.same
  select := selected
  agrees v _ _ := v.selected_iff
  digest t k := same_hash (selection t k)
  fresh := fresh _
end Table

abbrev Request (K := OwnerKey.Key) [ContentKey K] [Inhabited K] := WordSet.Request K

theorem Request.matching [DecidableEq K] (r : Request K) :
    (if r.has then some r.key else none) = Table.lookup r.t r.query := by
  have v : Table.Valid r.t := r.invariant
  have mem : r.has ↔ r.key∈r.t.items := decide_eq_true_iff
  split
  · rename_i yes
    exact (v.hits.mpr ⟨mem.mp yes,Table.selection ..⟩).symm
  · rename_i no
    symm
    apply List.find?_eq_none.mpr
    intro x h e
    have eq : x=r.key := (v.selected_iff h).mp e
    exact no (mem.mpr (eq ▸ h))

instance [Operations K] [DecidableEq Instr] : WordSet.Find.Compare K where
  read? p q := do
    let c ← Operations.equal? (K:=K) p q
    return ⟨c.cost,fun x => c.run x.item x.key⟩
end Vive.Core.Reference.Library.OwnerSet
