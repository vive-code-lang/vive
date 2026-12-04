-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.Put

/-! A sequence of edits records its successful logical
    indexes. Replacement is last-write-wins at each index,
    preserving the head, capacity, count and other residents. -/
namespace Vive.Core.Reference.Library.Collection

namespace Ring

def kind (pair : Bool) := if pair then Kind.pair else Kind.iter
def query (pair side : Bool) := if pair then Query.run side else Query.iter side
@[simp] theorem kind_ : (query m b).kind=kind m := by cases m <;> rfl
structure State (pair : Bool) where
  req : Request
  proper : req.proper (kind pair)
structure Edit where
  side : Bool
  index : UInt64
  value : Value
namespace Visit
variable {k} (v : Visit k)
def after : Request := {v.R with ring:=v.closed,valid:=v.R.valid.change v.inside v.value,first:=v.low.toUInt64,second:=v.high.toUInt64}
@[simp] theorem low_ : v.after.lo=v.low := UInt64.toNat_ofNat_of_lt' v.after_fit.1
@[simp] theorem high_ : v.after.hi=v.high := UInt64.toNat_ofNat_of_lt' v.after_fit.2
theorem proper : v.after.proper k := by
  have p : v.R.proper v.query.kind := v.request.property
  have ok : v.R.active v.query := v.active
  have eq : v.after.len=v.R.len := rfl
  have next : v.after.ring.first=v.R.ring.first := by simp [after,closed,Data.first,Data.changed,Data.cap]
  have second : v.after.ring.second=v.R.ring.second := by rw [Data.second,next];rfl
  change (v.after).proper _
  generalize ha : v.after=a
  have left : a.lo=v.R.lower v.query := by rw [←ha,low_]
  have right : a.hi=v.R.upper v.query := by rw [←ha,high_]
  rw [ha] at eq next second
  rw [←v.kind]
  generalize v.query=q at *
  cases q with
  | index=>exact True.intro
  | iter d=>
    change a.lo≤a.hi ∧ a.hi≤a.len
    change v.R.lo≤v.R.hi ∧ v.R.hi≤v.R.len at p
    change v.R.lo<v.R.hi at ok
    rw [left,right,eq]
    cases d <;> simp [Request.lower,Request.upper] <;> omega
  | run d=>
    change a.lo=a.ring.first ∧ a.hi=a.ring.second
    rw [left,right,next,second];exact p
theorem same : v.after.token k=v.R.result v.query v.value := by
  unfold Request.token Request.result
  rw [low_,high_,v.kind];rfl
end Visit
namespace State
variable {m : Bool} (s : State m) (x : Edit)
def request := {s.req with index:=x.index}
def case_ : Case (query m x.side) :=
  ⟨s.request x,by rw [kind_]; cases m <;> exact s.proper⟩
abbrev ready := (s.request x).active (query m x.side)
def visit (v : s.ready x) : Visit (kind m) := ⟨query m x.side,kind_,s.case_ x,v,x.value⟩
def pos := (s.request x).pos (query m x.side)
theorem within (h : s.ready x) : s.pos x<s.req.len := (s.visit x h).inside
def token := s.req.token (kind m)
def changed (h : s.ready x) : State m := ⟨(s.visit x h).after,(s.visit x h).proper⟩
def move := if h : s.ready x then s.changed x h else s
def update := if s.ready x then [(s.pos x,x.value)] else []
def final (s : State m) : List Edit → State m
  | [] => s
  | x::xs => (s.move x).final xs
def log (s : State m) : List Edit → List (Nat×Value)
  | [] => []
  | x::xs => s.update x++(s.move x).log xs
def attrs := (s.req.len,s.req.ring.cap,s.req.ring.head,s.req.policy,s.req.mem)
theorem stable : (s.move x).attrs=s.attrs := by
  unfold move;split
  · change (s.req.len,(s.req.ring.changed (s.pos x) x.value).cap,s.req.ring.head,s.req.policy,s.req.mem)=_
    rw [Data.cap_changed];rfl
  · rfl
theorem attributes (xs : List Edit) : (s.final xs).attrs=s.attrs := by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>rw [final,ih,stable]
def replay (j : Nat) (old : Value) : List (Nat×Value) → Value
  | []=>old
  | (i,v)::xs=>replay j (if i=j then v else old) xs
theorem resident (xs : List Edit) (hj : j<s.req.len) :
    (s.final xs).req.ring.at_ j=replay j (s.req.ring.at_ j) (s.log xs) := by
  induction xs generalizing s with
  | nil=>rfl
  | cons x xs ih=>
    have len : (s.move x).req.len=s.req.len:=congrArg Prod.fst (stable s x)
    rw [final,ih _ (len.symm ▸ hj),log]
    by_cases h : s.ready x
    · have eq : (s.move x).req.ring=s.req.ring.changed (s.pos x) x.value := by rw [move,dif_pos h];rfl
      rw [update,if_pos h,eq,s.req.valid.updated (s.within x h) hj];rfl
    · rw [update,if_neg h,move,dif_neg h];rfl
def runs (r : Request) : State true :=
  let a : r.ring.first<2^64 := Nat.lt_of_le_of_lt (Nat.min_le_left ..) r.valid.fits.2.2
  let z : r.ring.second<2^64 := Nat.lt_of_le_of_lt (Nat.sub_le ..) r.valid.fits.2.2
  ⟨{r with first:=r.ring.first.toUInt64,second:=r.ring.second.toUInt64},⟨UInt64.toNat_ofNat_of_lt' a,UInt64.toNat_ofNat_of_lt' z⟩⟩
def range (r : Request) (v : r.bounded) : State false := ⟨r,v⟩
def all (r : Request) : State false :=
  ⟨{r with first:=0,second:=r.len.toUInt64},⟨Nat.zero_le _,by
    change r.len.toUInt64.toNat≤r.len
    rw [UInt64.toNat_ofNat_of_lt' (show r.len<2^64 from r.valid.fits.2.2)];exact Nat.le_refl _⟩⟩
end State
end Ring

end Vive.Core.Reference.Library.Collection
