-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SetProbe.Model
import Vive.Core.Reference.Library.WordSet.Lookup
import Vive.Core.Reference.Library.OwnerKey.Equal

/-! Equal contents route to the same bucket. Resolving a query to
    the resident identity preserves the predecessor and slot index. -/
namespace Vive.Core.Reference.Library.OwnerSet
open OwnerKey (Key)
open WordSet (Cut found)

instance : WordSet.Key Key where
  default := ⟨0,#[],by decide⟩
  value := Key.owner
  digest := Key.hash
  work k := k.cells.size

def keys : SetProbe.Keys Key := ⟨Key.owner,Key.same,Key.hash,(·.cells.size)⟩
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
end Table

structure Request where
  table : Table
  valid : table.Valid
  key : Key
  policy : RunPolicy
  mem : Memory

namespace Request
def get (r : Request) := r.table.get
def selected (r : Request) := r.table.selected r.key
def probe (r : Request) : SetProbe.Query keys where
  dir := r.table.dir
  fits := r.valid.full.fits
  count := r.table.len
  cells := r.table.row.cells
  key := r.key
  get := r.get
  nodes := r.table.chain r.key
  walk := r.valid.full.paths.walk _
  slot := by
    intro i h
    have lt := Nat.lt_of_lt_of_le (r.valid.full.index h) r.valid.full.extent
    refine ⟨lt,?_⟩
    rw [r.table.row.read i lt,r.valid.full.cell h];rfl
  mem := r.mem
  policy := r.policy

def hit (r : Request) := r.table.lookup r.key
def index (r : Request) := found r.probe.cut

theorem home (r : Request) : WordSet.bucket r.table.cap r.selected=WordSet.bucket r.table.cap r.key := by
  change (r.selected.hash &&& _).toNat=_
  rw [show r.selected.hash=r.key.hash from Key.same_hash (r.table.selection r.key)];rfl

theorem cut (r : Request) : r.probe.cut=WordSet.locate r.table r.selected := by
  have equal : r.probe.nodes=r.table.chain r.selected := by unfold WordSet.Table.chain;rw [r.home];rfl
  rw [SetProbe.Query.cut,equal]
  apply Cut.agree
  intro i h
  change (r.table.get i).same r.key=(r.table.get i==r.selected)
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  apply r.valid.selected_iff
  exact (WordSet.resident _).mpr ⟨i,r.valid.full.stored h⟩

theorem aligned (r : Request) : r.index=WordSet.place? r.table r.selected := congrArg found r.cut

theorem matching (r : Request) : r.index.map r.get=r.hit := by
  rw [r.aligned]
  cases h : WordSet.place? r.table r.selected with
  | none =>
    have no : r.selected∉r.table.items := by simpa [WordSet.Table.contains,h] using (WordSet.member r.valid.full r.selected).symm
    cases e : r.hit with
    | none => rfl
    | some y =>
      unfold hit at e
      have mem := (r.valid.hits.mp e).1
      exact (no (show r.selected∈r.table.items by simpa [selected,Table.selected,e] using mem)).elim
  | some i =>
    have e : r.get i=r.selected := (WordSet.hit_ _ _ _ h).2
    change some (r.get i)=r.table.lookup r.key
    rw [e]
    exact (r.valid.hits.mpr ⟨(WordSet.resident _).mpr ⟨i,WordSet.hit r.valid.full h⟩,r.table.selection _⟩).symm
end Request
end Vive.Core.Reference.Library.OwnerSet
