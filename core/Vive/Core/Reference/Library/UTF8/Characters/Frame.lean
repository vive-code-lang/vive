-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Characters.Cursor

/-! The selected worker encodes the original byte base and the
    unread endpoints. Relative indices fit a word and designate
    the first byte of the selected Unicode scalar. -/
namespace Vive.Core.Reference.Library.UTF8.Characters

open Collection (Input evaluate index interpret value)
open Collection.Stages
open Plan (front)
variable (s : Cursor)
def Cursor.env := {s.text with scalar := fun
  | "base" => s.base.toUInt64
  | "front" => s.lo.toUInt64
  | "limit" => s.hi.toUInt64
  | k => s.text.scalar k}
theorem Cursor.lowBound : s.lo≤s.hi := s.spelling.le
theorem Cursor.capacity : s.hi<2^64 := Nat.lt_of_le_of_lt s.high s.bound
namespace Frame
@[simp] theorem view : data s.env=data s.text := rfl
@[simp] theorem len : total s.env=total s.text := rfl
@[simp] theorem memory : s.env.mem=s.text.mem := rfl
@[simp] theorem policy : s.env.policy=s.text.policy := rfl
@[simp] theorem text : value s.env Plan.owner=s.owner := rfl
@[simp] theorem base_ : index s.env Plan.base=s.base :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.le_trans s.low s.lowBound) s.capacity)
@[simp] theorem front_ : index s.env front=s.lo :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt s.lowBound s.capacity)
@[simp] theorem back_ : index s.env Plan.limit=s.hi := UInt64.toNat_ofNat_of_lt' s.capacity
theorem input (idx : Bool) : interpret s.env (Plan.args idx)=s.fields idx none := by cases idx <;> rfl
theorem position (h : s.item b=some a) : Present s.env a := by
  have c := s.chosen h
  exact ⟨c.valid,Nat.le_trans c.upper s.high,s.bound⟩
def loc (b : Bool) (a : Letter) := if b then a.base else a.end_
theorem reached (h : s.item b=some a) : Continues s.env (Plan.decode b) (decoded s.env (loc b a) a.code) := by
  have hit := (s.chosen h).hit
  cases b
  · exact forward (position s h) ((front_ s).trans hit.symm)
  · exact backward (position s h) ((back_ s).trans hit.symm)
theorem word (r : Input) (h : index r i=n) : evaluate r i=n.toUInt64 := by rw [←h]; simp [index]
def token (b : Bool) (i : Plan.Word) := if b then Plan.token front i else Plan.token i Plan.limit
private theorem update (h : s.item b=some a) (eq : index s.env i=loc b a) :
    value s.env (token b i)=(s.next b).token := by
  have p := word s.env eq
  unfold Cursor.token Cursor.lo Cursor.hi
  rw [s.moved h,Cursor.next_base]
  cases b <;> simp [token,Plan.token,Span.trim,p,loc,word _ (base_ s),word _ (front_ s),word _ (back_ s)]
def at_ (b : Bool) (i : Plan.Word) := (if b then i else front)-Plan.base
private theorem relative (h : s.item b=some a) (eq : index s.env i=loc b a) :
    value s.env (Collection.bits (at_ b i))=(s.next b).index_ a := by
  have t := s.chosen h
  have e : index s.env (if b then i else front)=a.base := by
    cases b
    · exact (front_ s).trans t.hit.symm
    · exact eq
  have le : index s.env Plan.base≤index s.env (if b then i else front) := by
    rw [base_,e]; exact Nat.le_trans s.low t.lower
  have val : index s.env (at_ b i)=a.base-s.base := by rw [at_,Collection.Laws.sub _ le,base_,e]
  simp [word _ val,Cursor.index_]
def fields (idx back : Bool) (pos code : Plan.Word) :=
  Plan.fields idx (token back pos) (Collection.bits (at_ back pos)) (Plan.scalar code)
theorem returned (h : s.item b=some a) (i : index s.env pos=loc b a) (v : index s.env code=a.code) :
    interpret s.env (fields idx b pos code) = (s.next b).fields idx (some a) := by
  have own : (s.next b).owner=s.owner := by simp [Cursor.owner]
  have val : value s.env (Plan.scalar code)=Cursor.scalar a := by simp [Plan.scalar,Cursor.scalar,word _ v]
  cases idx <;> simp [interpret,fields,Plan.fields,Cursor.fields,update s h i,relative s h i,val,own]
end Frame

end Vive.Core.Reference.Library.UTF8.Characters
