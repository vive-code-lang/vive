-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Edit.Plan

namespace Vive.Core.Reference.Library.PackedKey.Edit
open Adapter

def Path.store : Path → Store
  | .one _ => .leading | .two => .trailing | _ => .original
def Path.amount : Path → F
  | .one true => n | _ => room
def reg (a : F) : Slot := .word a.asNumber
def cell (s : Store) : Slot := .object (.atom s)
def key (a : Store) : Slot := .object (.tuple [.atom a,.word (.ref size)])
def row (a : Store) := #[key a,reg i,reg wire,reg n]
def pattern (s : Path) : Pattern F Part := ⟨row .original,s != .declined,row s.store,0⟩

theorem meaning (s : tree.Leaf) (x : Input s) :
    (pattern s.out).eval (world s x)=x.val.spec := by
  rw [route x]
  unfold path Request.spec Request.result
  by_cases ok : x.val.valid
  · rw [if_pos ok,decide_eq_true ok]
    by_cases z : x.val.n=0
    · rw [if_pos z,if_neg (by omega)];rfl
    rw [if_neg z,if_pos (show x.val.valid ∧ x.val.n>0 from ⟨ok,by omega⟩)]
    have low : x.val.first=min x.val.n (8-x.val.skip) := rfl
    by_cases short : x.val.n<8-x.val.skip
    · rw [if_pos short,if_neg (by omega)];rfl
    rw [if_neg short];by_cases long : 8-x.val.skip<x.val.n
    · rw [if_pos long,if_pos (by omega)];rfl
    · rw [if_neg long,if_neg (by omega)];rfl
  · rw [if_neg ok,decide_eq_false ok,if_neg (fun h => ok h.1)];rfl

def Path.active (b : Path) := b != .empty && b != .declined
theorem ready (x : Input s) (h : s.out.active) : x.val.valid ∧ 0<x.val.n := by
  rw [route x] at h
  by_cases ok : x.val.valid
  · refine ⟨ok,?_⟩
    by_cases z : x.val.n=0
    · simp [path,ok,z,Path.active] at h
    · omega
  · simp [path,ok,Path.active] at h

theorem amount (x : Input s) (h : s.out.active) : eval x.val s.out.amount=x.val.first.toUInt64 := by
  obtain ⟨ok,nz⟩ := ready x h
  rw [route x,path,if_pos ok,if_neg (by omega)]
  by_cases short : x.val.n<8-x.val.skip
  · rw [if_pos short,Request.first,Nat.min_eq_left (Nat.le_of_lt short)]
    exact UInt64.ofNat_toNat.symm
  rw [if_neg short,Request.first,Nat.min_eq_right (Nat.le_of_not_gt short)]
  split <;>exact readRoom x.val

theorem split (x : Input s) (h : s.out=.two) : x.val.first<x.val.n := by
  have act : s.out.active := by rw [h];rfl
  obtain ⟨ok,nz⟩ := ready x act
  rw [route x,path,if_pos ok,if_neg (by omega)] at h
  unfold Request.first
  split at h
  · contradiction
  · split at h
    · omega
    · contradiction
end Vive.Core.Reference.Library.PackedKey.Edit
