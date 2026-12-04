-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Fixed.Model
import Vive.Core.Reference.Library.Collection.Dense.Split.Model

/-! A row push handles a zero-capacity destination by reserving
    for exactly one row. The ensuing append is then prepaid. A
    refusal retains both source values and the held count. -/
namespace Vive.Core.Reference.Library.Collection

namespace Fixed

namespace Push
open Dense (Buffer)
structure Request where
  table : Table
  row : Buffer
  valid : table.Valid
  allocated : Dense.Valid row
  fits : row.len = table.width.toNat
  policy : RunPolicy
  mem : Memory
namespace Request
def space (r : Request) := r.table.count.toNat < 2^64-1
instance (r : Request) : Decidable r.space := by unfold space; infer_instance
def permit (r : Request) := Reference.request r.policy r.mem r.row.len
def initial (r : Request) : Capacity.Result_ :=
  if r.table.cells.cap=0 then ⟨r.permit.1,if r.permit.1 then r.row.len else 0,r.permit.2⟩
  else ⟨true,r.table.cells.cap,r.mem⟩
def dst (r : Request) := {r.table.cells with cap:=r.initial.cap}
theorem vacant (r : Request) (h : r.table.cells.cap=0) : r.table.cells.len=0 := by
  have := r.valid.allocation.1; omega
theorem unchanged (r : Request) (h : r.table.cells.cap≠0 ∨ r.initial.ok=false) : r.dst=r.table.cells := by
  by_cases z : r.table.cells.cap=0
  · have no : r.permit.1=false := by simpa [initial,z] using h.resolve_left (by simp [z])
    have cap : r.initial.cap=r.table.cells.cap := by simp [initial,z,no]
    rw [dst,cap]
  · simp [dst,initial,z]
theorem held (r : Request) : Dense.Valid r.dst := by
  by_cases z : r.table.cells.cap = 0
  · have empty := r.vacant z
    have lt := Nat.le_trans r.allocated.1 r.allocated.2
    unfold Dense.Valid Capacity.State.valid
    change r.table.cells.len≤r.initial.cap ∧ r.initial.cap≤Dense.limit
    simp only [initial,z,↓reduceIte,empty,Nat.zero_le,true_and]
    split
    · exact lt
    · exact Nat.zero_le _
  · rw [unchanged r (.inl z)]; exact r.valid.allocation
def join (r : Request) : Dense.Append.Request := ⟨r.dst,r.row,r.held,r.allocated,r.policy,r.initial.mem⟩
abbrev stage (r : Request) := r.join.result
theorem prepaid (r : Request) (z : r.table.cells.cap=0) (yes : r.initial.ok) :
    r.stage.ok = true ∧ r.stage.mem=r.initial.mem := by
  have allowed : r.permit.1 := by simpa [initial,z] using yes
  have size : r.join.dst.len+r.join.src.len≤r.join.dst.cap := by
    change r.table.cells.len+r.row.len≤r.initial.cap
    simp [initial,z,r.vacant z,allowed]
  rw [stage,Dense.Append.prepaid _ size]; exact ⟨rfl,rfl⟩
theorem rollback (r : Request) (yes : r.initial.ok) (deny : r.stage.ok=false) :
    r.stage.dst=r.table.cells ∧ r.stage.src=r.row ∧ r.stage.mem.held=r.mem.held := by
  obtain ⟨d,s,m⟩ := Dense.Append.declined r.join deny
  have n : r.table.cells.cap≠0 := by
    intro z; have h := (prepaid r z yes).1; rw [deny] at h; contradiction
  exact ⟨d.trans (r.unchanged (.inl n)),s,m.trans (by simp [join,initial,n])⟩
def advanced (r : Request) := {r.table with cells:=r.stage.dst,count:=r.table.count+1}
def ok (r : Request) := decide r.space && r.initial.ok && r.stage.ok
def table_ (r : Request) := if r.ok then r.advanced else r.table
def released (r : Request) := {r.stage.mem with held:=r.stage.mem.held-r.row.cap}
def after (r : Request) :=
  if r.space then if r.initial.ok then if r.stage.ok then r.released else r.stage.mem else r.initial.mem else r.mem
def args (r : Request) := #[some r.table.value,some (array r.row)]
def out (r : Request) := if r.ok then #[some r.advanced.value,none] else r.args
end Request
def spec (r : Request) : Adapter.Call := ⟨r.args,r.mem,r.policy,r.row.len,r.ok,r.out,r.after⟩
namespace Request
theorem added (r : Request) (ok : r.ok) : r.table_.count.toNat=r.table.count.toNat+1 ∧
    r.table_.width=r.table.width ∧ r.table_.cells.items=r.table.cells.items++r.row.items := by
  have success : r.space ∧ r.initial.ok ∧ r.stage.ok := by simpa [Request.ok,and_assoc] using ok
  have sum : r.table.count.toNat+1<2^64 := by have h:=success.1; unfold space at h; omega
  rw [table_,if_pos ok]
  refine ⟨?_,rfl,(Dense.Append.accepted _ success.2.2).1⟩
  change (r.table.count+1).toNat=_
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt sum
theorem maintains (r : Request) : r.table_.Valid := by
  by_cases ok : r.ok
  · obtain ⟨c,w,xs⟩ := added r ok
    refine ⟨?_,?_⟩
    · rw [table_,if_pos ok]; exact (Dense.Append.valid _).1
    · rw [c,w,Capacity.State.len,xs,Array.size_append,Nat.add_mul,Nat.one_mul,r.valid.length,←r.fits]; rfl
  · rw [table_,if_neg ok]; exact r.valid
theorem refused (r : Request) (no : r.ok=false) :
    r.out = r.args ∧ r.after.held=r.mem.held := by
  simp only [out,no,Bool.false_eq_true,↓reduceIte,true_and]
  unfold after
  split
  next enough =>
    split
    next first =>
      have last : r.stage.ok=false := by simpa [Request.ok,enough,first] using no
      rw [last]; exact (rollback r first last).2.2
    next deny =>
      by_cases z : r.table.cells.cap=0
      · have declined : r.permit.1=false := by simpa [initial,z] using deny
        simp only [initial,z,↓reduceIte,permit,Reference.request] at *
        split at declined <;> simp_all
      · simp [initial,z]
  next => rfl
end Request
end Push
end Fixed

end Vive.Core.Reference.Library.Collection
