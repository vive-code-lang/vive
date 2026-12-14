-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Erase
import Vive.Core.Reference.Library.SetProbe.Take

/-! A filter owns the set. Its predecessor points past the kept
    prefix of one bucket. Both decisions leave the same unread tail. -/
namespace Vive.Core.Reference.Library.WordSet.Filter
variable {K : Type} [Key K]

/-- Filtering follows the existing links without hashing. The digest
    records the bucket assignment of an arbitrary Reference value. -/
structure Member where
  digest : UInt64
  value : Value

instance : Key Member where
  default := ⟨0,.word 0⟩
  value := Member.value
  digest := Member.digest
  work _ := 0

structure Cursor (K : Type) [Key K] where
  t : Table K
  valid : t.Valid
  bin : Nat
  bound : bin≤dirs t.cap
  seen : List Nat
  rest : List Nat
  route : t.path (some bin)=seen++rest
  mem : Memory
  policy : RunPolicy

namespace Cursor
def pos (x : Cursor K) := pred (start x.bin) x.seen
def ptr (x : Cursor K) := (x.pos.offset x.t.cap).toUInt64
def token (x : Cursor K) := Value.record [x.t.owner,.word x.bin.toUInt64,.word x.ptr]
def index (x : Cursor K) := x.rest.headD 0
def addr (x : Cursor K) := (dirs x.t.cap+x.index).toUInt64
def probe (x : Cursor K) := Value.record [x.token,.word x.index.toUInt64,.word x.addr]
def atBin (x : Cursor K) (b : Nat) (le : b≤dirs x.t.cap) : Cursor K :=
  {x with bin:=b,bound:=le,seen:=[],rest:=x.t.path (some b),route:=rfl}
def begin_ (x : Cursor K) :=
  x.atBin (if x.t.len=0 then dirs x.t.cap else 0) (by split <;> omega)

theorem active {t : Table K} (v : t.Valid) (h : i∈t.path (some b)) : b<dirs t.cap := by
  have name : bucket t.cap (t.get i)=b := by
    simpa [placeAt,v.stored h] using (v.paths.mem _ _).mp h
  rw [←name]
  exact bucket_lt v.fits (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le (v.index h) v.extent)) _

variable {x : Cursor K}
theorem backed (h : x.bin<dirs x.t.cap) : x.pos.backed x.t.cap := by
  rcases pred_address (start x.bin) x.seen with e | ⟨i,live,e⟩
  · rw [pos,e];exact h
  · rw [pos,e];exact Nat.lt_of_lt_of_le (x.valid.index (x.route.symm ▸ List.mem_append_left _ live)) x.valid.extent
theorem link (x : Cursor K) : x.t.links x.pos=first x.rest :=
  (x.valid.paths.routed x.route).head
theorem more (h : x.rest≠[]) : x.rest=x.index::x.rest.tail := by
  unfold index;cases e:x.rest <;> first | contradiction | rfl
theorem live (h : x.rest≠[]) : x.index∈x.t.path (some x.bin) :=
  x.route.symm ▸ List.mem_append_right _ ((more h).symm ▸ List.mem_cons_self)
theorem exhausted (h : x.bin=dirs x.t.cap) : x.rest=[] := by
  apply Classical.byContradiction
  intro ne
  have := active x.valid (live ne)
  omega
end Cursor

abbrev Probe (K : Type) [Key K] := {x : Cursor K // x.rest≠[]}
namespace Probe
def raw (v : Probe K) : SetProbe.Take.Input K :=
  let x := v.val
  have live := Cursor.live v.property
  {row:=x.t.row,dir:=x.t.dir,top:=x.t.top,pos:=x.pos,idx:=x.index,value:=x.t.get x.index,
   fits:=x.valid.fits,pred:=Cursor.backed (Cursor.active x.valid live),
   inside:=Nat.lt_of_lt_of_le (x.valid.index live) x.valid.extent,width:=rfl,
   item:=by change x.t.slots[x.index]?.join=_;rw [x.valid.stored live];rfl,
   mem:=x.mem,policy:=x.policy,bucket:=x.bin.toUInt64}
theorem selected (v : Probe K) : v.val.t.path (some v.val.bin)=v.val.seen++v.val.index::v.val.rest.tail :=
  v.val.route.trans (congrArg _ (Cursor.more v.property))
def keep (v : Probe K) : Cursor K :=
  let x := v.val
  {x with seen:=x.seen++[x.index],rest:=x.rest.tail,route:=by rw [List.append_assoc];exact selected v}
def take (v : Probe K) : Cursor K :=
  let x := v.val
  {x with t:=x.t.recycle x.bin x.seen x.index x.rest.tail,valid:=x.valid.recycle (selected v),
          rest:=x.rest.tail,route:=by simp [Table.path,Table.recycle,Forest.recycle,Forest.insert,Forest.remove,Forest.update]}
theorem removed (v : Probe K) : Added v.take.t.items v.val.t.items v.raw.value :=
  Cells.removed (v.val.valid.stored (Cursor.live v.property))
theorem kept (v : Probe K) : v.keep.token=v.raw.scan v.raw.before v.raw.next := by
  have e : v.keep.pos=.link v.val.index := pred_append ..
  simp only [Cursor.token,Cursor.ptr,e];rfl
theorem taken (v : Probe K) : v.take.token=v.raw.scan v.raw.after v.raw.ptr := by
  let t := v.val.t
  let u := v.take.t
  have row : u.row=t.row.take v.val.index := Cells.image_erase (v.val.valid.stored (Cursor.live v.property)) _
  have top : u.top=t.top := Cells.erase_size ..
  have dir : u.dir=v.raw.threaded.set vacant (encode v.val.index) := Forest.recycled v.raw.pred
  have free : u.links vacant=encode v.val.index := by
    change u.dir.links vacant=_
    rw [dir];simp only [Directory.set,same]
  have owner : u.owner=v.raw.after := by
    rw [Table.owner,top,row,free,show u.dir.owner=v.raw.threaded.owner by rw [dir,Directory.free]];rfl
  change Value.record [u.owner,_,_]=_
  rw [owner];rfl

def spec (op : SetProbe.Take.Action) (v : Probe K) := SetProbe.Take.action op v.raw
def certify? (op : SetProbe.Take.Action) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (spec (K:=K) op) p q) := do
  let c ← SetProbe.Take.action? K op p q
  return ⟨c.cost,fun v => c.executes v.raw⟩
end Probe
end Vive.Core.Reference.Library.WordSet.Filter
