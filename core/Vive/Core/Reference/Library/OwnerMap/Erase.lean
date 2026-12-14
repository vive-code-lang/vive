-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerMap.Model
import Vive.Core.Reference.Library.WordMap.Remove.Repair

/-! The backward shift moves complete residents. The physical proof
    preserves the full keys, including their identities. Structural
    lookup on the repaired map excludes only the queried contents. -/
namespace Vive.Core.Reference.Library.OwnerMap.Table
open OwnerKey (Key)
variable {t : Table} {k : Key} {x y : Pair}

def erase (t : Table) (k : Key) : Table :=
  let s := t.search k
  if s.get.isSome then (WordMap.Remove.erased t s.cursor).table else t

theorem Valid.survivors (v : t.Valid) (h : (t.search k).get=some x) (y : Pair) :
    y∈(t.erase k).entries ↔ y∈t.entries ∧ y.key≠x.key := by
  have i := v.hit h
  have done := WordMap.Remove.corrected v.full i
  simp only [erase,h,Option.isSome_some,↓reduceIte]
  cases y with
  | mk a b =>
    rw [WordMap.Table.member,WordMap.Table.member,←done.valid.unique.lookup,←v.full.unique.lookup,
        done.lookup,v.full.unique.removed i]
    split <;> simp_all

theorem Valid.erased (v : t.Valid) (k : Key) : (t.erase k).Valid := by
  cases h : (t.search k).get with
  | none => simpa [erase,h] using v
  | some x =>
    have w : WordMap.Table.Valid (t.erase k) := by
      simpa [erase,h] using (WordMap.Remove.corrected v.full (v.hit h)).valid
    exact v.inherited w (fun y mem => ((v.survivors h y).mp mem).1)

theorem Valid.size (v : t.Valid) (k : Key) :
    (t.erase k).width=t.width ∧ (t.erase k).len + (if (t.search k).get.isSome then 1 else 0)=t.len := by
  cases h : (t.search k).get with
  | none => simp [erase,h]
  | some x =>
    have i := v.hit h
    have done := WordMap.Remove.corrected v.full i
    simp only [erase,h,Option.isSome_some,↓reduceIte,done.layout,done.count,true_and]
    exact WordMap.Table.erase_len i

theorem Valid.remaining (v : t.Valid) (k : Key) (y : Pair) :
    y∈(t.erase k).entries ↔ y∈t.entries ∧ ¬y.key.same k := by
  cases h : (t.search k).get with
  | none =>
    have no : ∀ y∈t.entries, ¬y.key.same k := List.find?_eq_none.mp h
    rw [show t.erase k=t by simp [erase,h]]
    exact ⟨fun m => ⟨m,no y m⟩,And.left⟩
  | some x =>
    rw [v.survivors h y]
    constructor
    · rintro ⟨m,ne⟩
      exact ⟨m,fun yes => ne (congrArg WordMap.Pair.key (Option.some.inj (((hits v).mpr ⟨m,yes⟩).symm.trans h)))⟩
    · rintro ⟨m,no⟩
      exact ⟨m,fun e => no (e.symm ▸ ((hits v).mp h).2)⟩

theorem Valid.lookup (v : t.Valid) (k query : Key) :
    ((t.erase k).search query).get=if query.same k then none else (t.search query).get := by
  apply Option.ext
  intro y
  change _=some y ↔ _=some y
  rw [hits (v.erased k),v.remaining k]
  by_cases same : query.same k
  · rw [if_pos same]
    constructor
    · rintro ⟨⟨_,no⟩,yes⟩
      exact (no (decide_eq_true ((of_decide_eq_true yes).trans (of_decide_eq_true same)))).elim
    · intro h;contradiction
  · rw [if_neg same,hits v]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hit =>
      same (decide_eq_true ((of_decide_eq_true h.2).symm.trans (of_decide_eq_true hit)))⟩,h.2⟩⟩
end Vive.Core.Reference.Library.OwnerMap.Table
