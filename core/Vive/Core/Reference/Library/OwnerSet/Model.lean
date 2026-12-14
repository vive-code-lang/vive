-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Find
import Vive.Core.Reference.Library.OwnerKey.Equal

/-! Equal contents route to the same bucket. Resolving a query to
    the resident identity preserves the predecessor and slot index. -/
namespace Vive.Core.Reference.Library.OwnerSet
open OwnerKey (Key)
open Adapter

instance : WordSet.Key Key where
  default := ⟨0,#[],by decide⟩
  value := Key.owner
  digest := Key.hash
  work k := k.cells.size

abbrev Table := WordSet.Table Key
namespace Table
def lookup (t : Table) (k : Key) := t.items.find? (·.same k)
def selected (t : Table) (k : Key) := (t.lookup k).getD k

structure Valid (t : Table) : Prop where
  full : WordSet.Table.Valid t
  distinct : ∀ {x y : Key}, x∈t.items → y∈t.items → x.same y → x=y

variable {t : Table} {k x : Key}
theorem selection (t : Table) (k : Key) : (t.selected k).same k := by
  unfold selected
  cases h : t.lookup k with
  | none => exact decide_eq_true rfl
  | some x => exact List.find?_some (p:=fun z : Key => z.same k) h

theorem Valid.hits (v : t.Valid) : t.lookup k=some x ↔ x∈t.items ∧ x.same k := by
  constructor
  · exact fun h => ⟨List.mem_of_find?_eq_some h,List.find?_some (p:=fun z : Key => z.same k) h⟩
  · rintro ⟨mem,yes⟩
    cases h : t.lookup k with
    | none => exact (List.find?_eq_none.mp h x mem yes).elim
    | some y =>
      have other : y.same k := List.find?_some (p:=fun z : Key => z.same k) h
      rw [v.distinct (List.mem_of_find?_eq_some h) mem (Key.same_of_match other yes)]

theorem Valid.selected_iff (v : t.Valid) (live : x∈t.items) :
    x.same k ↔ x=t.selected k := by
  constructor
  · intro yes
    have h := v.hits.mpr ⟨live,yes⟩
    simp [selected,h]
  · intro e;rw [e];exact t.selection k
theorem fresh (t : Table) (k : Key) (h : t.selected k∉t.items) : t.selected k=k := by
  cases e : t.lookup k with
  | none => simp [selected,e]
  | some x =>
    have live : x∈t.items := List.mem_of_find?_eq_some e
    exact (h (by simpa [selected,e] using live)).elim

instance : WordSet.QueryKey Key where
  valid := Valid
  full := Valid.full
  same := Key.same
  select := selected
  agrees v _ _ := v.selected_iff
  digest t k := Key.same_hash (selection t k)
  fresh := fresh _
end Table

abbrev Request := WordSet.Request Key

theorem Request.matching (r : Request) :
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

instance [DecidableEq Instr] : WordSet.Find.Compare Key where
  read? p q := do
    let c ← OwnerKey.Equal.certify? q
    return ⟨⟨7,6⟩,fun x => by
      change Returns p _ (7+6*x.key.cells.size) _ _ _ _ _
      rw [Nat.add_comm 7]
      exact OwnerKey.Equal.Certificate.compares c.down x.item x.key 1⟩
end Vive.Core.Reference.Library.OwnerSet
