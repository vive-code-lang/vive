-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Fixed.Representation
import Vive.Core.Reference.Library.Collection.Fixed.Lookup
import Vive.Core.Reference.Library.Collection.Laws.Construction.Text

/-! A table built by supplying fixed rows. Each attempted row has
    the witnessed width. The logical sequence consists of the
    rows accepted by the policy, in input order. -/
namespace Vive.Core.Reference.Library.Collection

namespace Fixed

structure Start where
  size : UInt64
  count : UInt64
  mem : Memory
  policy : RunPolicy
namespace Start
def assign (r : Start) : Collection.Input where
  scalar id := if id=="rowWidth" then r.size else r.count
  mem := r.mem
  policy := r.policy
def n (r : Start) := r.size.toNat*r.count.toNat
def initial (r : Start) := newTable r.size r.n
def output (r : Start) := #[none,word r.count,some r.initial.value]
def plan (r : Start) : Construction.Plan :=
  ⟨#[some (width r.size),word r.count,none],r.output,if r.n<2^64 then some [⟨.buffer,r.n⟩] else none⟩
def spec (r : Start) := r.plan.spec r.assign
def read? := Delegate.lift (c:=Construction.Row.init) spec assign (fun r => Construction.Row.exact r.assign)
theorem created (r : Start) (ok : r.spec.ok) : Represents r.initial [] ∧ r.spec.out=r.output := by
  by_cases fit : r.n<2^64
  · have limit : r.n≤Dense.limit := by change r.n ≤ 2^64-1; omega
    refine ⟨empty r.n limit r.size,?_⟩
    simp only [spec,plan,fit,↓reduceIte,Construction.Plan.spec,Bundle.result] at ok ⊢
    rw [if_pos ok]
  · simp [spec,plan,fit,Construction.Plan.spec,Construction.reject] at ok
end Start
structure Session (size : UInt64) where
  table : Table
  rows : Rows
  rep : Represents table rows
  fixed : table.width=size
  mem : Memory
  policy : RunPolicy
structure Item (size : UInt64) where
  data : Dense.Buffer
  valid : Dense.Valid data
  width : data.len=size.toNat
def Start.session (r : Start) (ok : r.spec.ok) : Session r.size :=
  ⟨r.initial,[],(r.created ok).1,rfl,r.spec.final,r.policy⟩
namespace Session
def box (s : Session w) (x : Item w) : Fixed.Input ArrayInput := ⟨⟨w,x.data,x.valid⟩,s.policy,s.mem⟩
theorem taken (s : Session w) (x : Item w) : (arrange (s.box x)).ok ∧
    (arrange (s.box x)).out=#[witness w,none,some (array x.data)] := by
  simp [arrange,box,Input.call,x.width]
def request (s : Session w) (x : Item w) : Push.Request :=
  ⟨s.table,x.data,s.rep.valid,x.valid,by rw [s.fixed]; exact x.width,s.policy,s.mem⟩
def next (s : Session w) (x : Item w) : Session w :=
  let r := s.request x
  ⟨r.table_,if r.ok then s.rows++[x.data.items.toList] else s.rows,r.updates s.rep,by
    unfold Push.Request.table_
    split <;> exact s.fixed,r.after,s.policy⟩
def accept (s : Session w) (x : Item w) := (s.request x).ok
def final (s : Session w) : List (Item w) → Session w
  | [] => s | x::xs => final (s.next x) xs
def accepted (s : Session w) : List (Item w) → Rows
  | [] => []
  | x::xs =>
    let tail := accepted (s.next x) xs
    if s.accept x then x.data.items.toList :: tail else tail
theorem contents (s : Session w) (xs : List (Item w)) :
    (s.final xs).rows=s.rows++s.accepted xs := by
  induction xs generalizing s with
  | nil => simp [final,accepted]
  | cons x xs ih =>
    rw [final,ih,accepted]
    have add : (s.next x).rows=if s.accept x then s.rows++[x.data.items.toList] else s.rows := rfl
    rw [add]; cases s.accept x <;> simp
def asSource (s : Session w) : Fixed.Input Fixed.Source := ⟨⟨s.table,s.rep.valid⟩,s.policy,s.mem⟩
def query (s : Session w) (i : UInt64) : Fixed.Input (Fixed.Source × UInt64) := ⟨(s.asSource.data,i),s.policy,s.mem⟩
end Session

end Fixed

end Vive.Core.Reference.Library.Collection
