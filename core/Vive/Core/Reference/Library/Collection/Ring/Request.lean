-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.Model
import Vive.Core.Reference.Library.Collection.Ring.Plan

/-! A successful opening creates one vacancy at the selected
    logical index and transfers its former resident. A put
    refills exactly this slot and recovers the complete ring. -/
namespace Vive.Core.Reference.Library.Collection

namespace Ring

namespace Data
variable {r : Data} (v : r.Valid) (h : i<r.len)
@[simp] theorem cap_changed (r : Data) (i x) : (r.changed i x).cap=r.cap := by simp [cap,changed]
include v h
theorem Valid.change (x : Value) : (r.changed i x).Valid := by
  refine ⟨by rw [cap_changed];exact v.limit,by rw [cap_changed];exact v.head,by rw [cap_changed];exact v.length,?_,?_⟩
  · exact (Sparse.Occupancy.replace (v.cell h) x).trans v.count
  · intro j hj
    change j<r.len at hj
    rw [v.filled h hj,v.updated h hj,v.live j hj]
    split <;> rfl
theorem Valid.removed : Store.count (r.remove i).cells=r.len-1 := by
  have a : Store.count (r.remove i).cells+1=Store.count r.cells := Sparse.Occupancy.remove (v.cell h)
  rw [v.count] at a;omega
theorem Valid.vacant : (r.remove i).cells[r.bucket i]?=some none := by
  simp [remove,Array.set!_eq_setIfInBounds,show r.bucket i<r.cells.size from v.inside h]
omit v h in
theorem overwrite (r : Data) (i x) : (r.remove i).cells.set! (r.bucket i) (some x)=(r.changed i x).cells := by
  simp [remove,changed,Array.set!_eq_setIfInBounds]
theorem Valid.returns : r.changed i (r.at_ i)=r := by rw [changed,Sparse.Occupancy.self (v.cell h)]
end Data

abbrev val (v : Nat) := Value.word v.toUInt64
def wrap (k : Kind) (v : Value) (lo hi : Nat) := role Value.record k v (val lo) (val hi)
structure Request where
  ring : Data
  valid : ring.Valid
  first : UInt64 := 0
  second : UInt64 := 0
  index : UInt64 := 0
  policy : RunPolicy := {}
  mem : Memory := {}
namespace Request
variable (r : Request)
abbrev lo := r.first.toNat
abbrev hi := r.second.toNat
abbrev at_ := r.index.toNat
abbrev len := r.ring.len
abbrev bounded := r.lo≤r.hi ∧ r.hi≤r.len
abbrev paired := r.lo=r.ring.first ∧ r.hi=r.ring.second
def proper : Kind→Prop | .entry=>True | .iter=>r.bounded | .pair=>r.paired
def pos : Query→Nat | .iter false=>r.lo | .iter true=>r.hi-1 | .run true=>r.lo+r.at_ | _=>r.at_
def lower : Query→Nat | .iter false=>r.lo+1 | _=>r.lo
def upper : Query→Nat | .iter true=>r.hi-1 | _=>r.hi
def active : Query→Prop | .iter _=>r.lo<r.hi | .index=>r.at_<r.len | .run b=>r.at_<(if b then r.hi else r.lo)
instance (q) : Decidable (r.active q) := by cases q <;> unfold active <;> infer_instance
theorem widths (v : r.paired) : r.lo+r.hi=r.len := by
  rw [v.1,v.2];unfold Data.second Data.first len;omega
theorem inside (p : r.proper q.kind) (a : r.active q) : r.pos q<r.len := by
  cases q with
  | index =>exact a
  | iter b =>cases b <;> simp [pos,active,proper,bounded,Query.kind] at * <;> omega
  | run b =>have := r.widths p;cases b <;> simp [pos,active] at * <;> omega
def bucket (q) := r.ring.bucket (r.pos q)
def item (q) := r.ring.at_ (r.pos q)
def token (k) := wrap k r.ring.value r.lo r.hi
def hold (q) := wrap q.kind (r.ring.entry (r.pos q)) (r.lower q) (r.upper q)
def changed (q) (v) := r.ring.changed (r.pos q) v
def result (q) (v) := wrap q.kind (r.changed q v).value (r.lower q) (r.upper q)
def call (fields : List (Option Value)) (out : Option (List (Option Value))) : Adapter.Call :=
  ⟨fields.toArray,r.mem,r.policy,0,out.isSome,(out.getD fields).toArray,r.mem⟩
def spec (q : Query) := r.call (args q (r.token q.kind) none none (Value.word r.index)) <|
  if r.active q then some (args q none (r.hold q) (r.item q) (Value.word r.index)) else none
def put (q : Query) (v : Value) := r.call [r.hold q,v,none] (some [none,none,some (r.result q v)])
def range (v : Bool) := if v then (r.lo,r.hi) else (0,r.len)
def full (a b : Nat) := wrap .iter r.ring.value a b
def start (range_ : Bool) :=
  let input := if range_ then [some (.word r.first),some (.word r.second)] else []
  let out := r.range range_
  r.call ([some r.ring.value]++input++[none]) (if !range_ || decide r.bounded then some ([none]++input++[some (r.full out.1 out.2)]) else none)
def pair := r.call [r.ring.value,none] (some [none,some (r.full r.ring.first r.ring.second)])
def piece (i n : Nat) := Value.record [val i,val n]
def shared :=
  let root := Value.reference r.ring.value
  r.call [root,none,none] (some [root,piece r.ring.head r.ring.first,piece 0 r.ring.second])
def lookup :=
  let root := Value.reference r.ring.value
  let i := Value.word r.index
  r.call [root,i,none] (if r.at_ < r.len then some [root,i,Value.reference (r.ring.at_ r.at_)] else none)
def close := r.call [r.token .iter,none] (some [none,some r.ring.value])
def size (paired : Bool) :=
  let orig := some (Value.reference (r.token .iter))
  r.call (orig::[none]++if paired then [none] else []) (some (orig::(if paired then [word r.first,word r.second] else [word (r.second-r.first)])))
end Request
def opened (b : Bool) (r : Request) := r.start b
def size (b : Bool) (r : Request) := r.size b
abbrev Case (q : Query) := {r : Request // r.proper q.kind}
structure Visit (k : Kind) where
  query : Query
  kind : query.kind=k
  request : Case query
  active : request.val.active query
  value : Value
def find (q : Query) (r : Case q) := r.val.spec q
def store (k : Kind) (v : Visit k) := v.request.val.put v.query v.value
end Ring

end Vive.Core.Reference.Library.Collection
