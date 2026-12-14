-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerMap.Probe
import Vive.Core.Reference.Library.WordMap.Lookup

/-! A query selects its resident key on a hit, and the offered key
    on a miss. Resolving the allocation identity this way lets a write
    reuse the physical probe, growth and insertion proofs. -/
namespace Vive.Core.Reference.Library.OwnerMap.Table
open ContentKey
variable {K : Type} [ContentKey K]
variable {t : Table K} {k : K}

def selected (t : Table K) (k : K) := ((t.search k).get.map WordMap.Pair.key).getD k

theorem selection (t : Table K) (k : K) : same (t.selected k) k := by
  unfold selected
  cases h : (t.search k).get with
  | none => exact decide_eq_true rfl
  | some x => exact List.find?_some (p:=(t.search k).accepts) h

theorem Valid.selected_iff (v : t.Valid) (k : K) (live : x∈t.entries) :
    same x.key k ↔ x.key=t.selected k := by
  constructor
  · intro yes
    have which : (t.search k).get=some x := (hits v).mpr ⟨live,yes⟩
    simp [selected,which]
  · intro e;rw [e];exact t.selection k

variable [DecidableEq K]

theorem Valid.canonical (v : t.Valid) (k : K) :
    (t.search k).get=(t.get (t.selected k)).map (WordMap.Pair.mk (t.selected k)) := by
  unfold selected
  cases h : (t.search k).get with
  | none =>
    have no : t.get k=none := by
      apply (WordMap.Table.missing ..).mpr
      intro i w found
      have live := (t.member _).mpr ⟨i,found⟩
      have yes : (t.search k).get=some ⟨k,w⟩ := (hits v).mpr ⟨live,decide_eq_true rfl⟩
      rw [h] at yes;contradiction
    simp [no]
  | some x =>
    cases x with
    | mk key val =>
      have there := WordMap.Table.stored v.full.unique (v.hit h)
      change some (WordMap.Pair.mk key val) = (t.get key).map (WordMap.Pair.mk key)
      rw [there];rfl

theorem Valid.fresh (v : t.Valid) (k : K) (no : t.get (t.selected k)=none) : t.selected k=k := by
  have miss : (t.search k).get=none := by rw [v.canonical,no];rfl
  simp [selected,miss]

theorem Valid.aligned (v : t.Valid) (k : K) :
    (t.search k).cursor=t.cursor (t.selected k) := by
  let actual := t.selected k
  have yes := selection t k
  have eq : digest actual=digest k := same_hash yes
  have addr : home t.width k=home t.width actual := by unfold home;rw [eq]
  apply MapProbe.Search.cursor_eq (s:=t.search k) (u:=WordMap.Table.search t actual) rfl addr
  intro x live
  change same x.key k = (x.key == actual)
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  exact v.selected_iff k live

instance : WordMap.QueryKey K := ⟨Valid,Valid.full,selected,Valid.fresh,work⟩

end Vive.Core.Reference.Library.OwnerMap.Table

namespace Vive.Core.Reference.Library.OwnerMap
open WordMap (QueryKey mask)
open ContentKey
variable {K : Type} [ContentKey K] [DecidableEq K]
variable {t : Table K}

theorem Probe.resolved (v : t.Valid) (k : K) (read : Pair K → Value) :
    Probe.result read t k=QueryKey.result read t k := by
  have hash := same_hash (t.selection k)
  dsimp only [Probe.result]
  rw [v.aligned k,v.canonical k]
  unfold MapProbe.Query.result
  change #[_,_,_,word (digest k),_,_] =
    #[_,_,_,word (digest (t.selected k)),_,(t.get (t.selected k)).map _]
  rw [hash]
  cases t.get (t.selected k) <;> rfl

instance [Operations K] : QueryKey.Reader K where
  read? p q := do
    let c ← Probe.certify? (K:=K) p q
    return ⟨c.cost,fun {policy m t k read} v => by
      have val : Table.Valid t := v
      have got := c.probe (policy:=policy) (m:=m) val k read
      rw [val.canonical k,Option.isSome_map',Probe.resolved val] at got
      exact got⟩

end Vive.Core.Reference.Library.OwnerMap
