-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Size

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Vacancy

open Resident.Stable (Indices)
open Traversal

structure Vacant where
  cells : Array (Option Value)
  width : cells.size < UInt64.size
  vacant : ∀ j : Nat, cells[j]?.join = none

def Vacant.model (s : Vacant) (pr : StructuralKeys.Plan) : Store where
  projection := pr
  n := 0
  cells := s.cells
  slot := id
  key := fun _ => .word 0
  value := fun _ => .word 0
  width := s.width
  length := Nat.zero_le _
  unique := fun _ _ lt => (Nat.not_lt_zero _ lt).elim
  resident := fun _ lt => (Nat.not_lt_zero _ lt).elim
  complete := fun j bad => by rw [s.vacant] at bad; contradiction
  valid := fun _ lt => (Nat.not_lt_zero _ lt).elim
  ordered := fun _ _ _ lt => (Nat.not_lt_zero _ lt).elim

def Vacant.fresh (n : Nat) (low : n < UInt64.size) : Vacant where
  cells := Array.replicate n none
  width := by simpa
  vacant := fun i => by by_cases h : i < n <;> simp [h]

structure Storage where
  slots : Vacant
  nodes : Indices
  links : Indices
  allocated : Bool
  words : nodes.size < UInt64.size
  capacity : links.size < UInt64.size
  unused : allocated = false → nodes.size = 0
  rooted : allocated = true → 40 ≤ nodes.size ∧ nodes.map 20 = 0 ∧ nodes.map 30 = 0

def root (allocated : Bool) := if allocated then 20 else 0
def top (allocated : Bool) : UInt64 := if allocated then 40 else 0

def Storage.model (b : Storage) (pr : StructuralKeys.Plan) : Arena where
  toStore := b.slots.model pr
  nodes := b.nodes
  links := b.links
  words := b.words
  root := root b.allocated
  topNode := top b.allocated
  freeNode := 0
  top := 0
  free := 0

private def leaf {v : Arena} (low : 40 ≤ v.nodes.size) (empty : v.cell 20 = 0) : Node v 20 0 0 where
  range := Nat.le_refl _
  last := Nat.zero_le _
  addr_ := by decide
  size := low
  count := 0
  width := Nat.zero_le _
  header := empty
  rank := id
  inside := by omega
  ordered := by omega
  binding := by omega

theorem empty_tree {v : Arena} (low : 40 ≤ v.nodes.size) (empty : v.cell 20 = 0) (marker : v.cell 30 = 0) :
    Tree v 20 0 0 1 := by
  let n := leaf low empty
  refine .leaf n marker ?_
  intro i k
  change i ≤ 0 at k
  have eq : i = 0 := by omega
  subst i
  rfl

def height (allocated : Bool) := if allocated then 1 else 0

theorem Storage.shape (s : Storage) (pr : StructuralKeys.Plan) : Shape (s.model pr) (height s.allocated) := by
  cases a : s.allocated
  · exact .inl ⟨by simp [model,root,a],s.unused a,rfl,rfl⟩
  · have h := s.rooted a
    have addr : (s.model pr).root = 20 := by simp [model,root,a]
    apply Or.inr
    rw [addr]
    exact empty_tree (v:=s.model pr) h.1 h.2.1 h.2.2

theorem Storage.valid (s : Storage) (pr : StructuralKeys.Plan) : Valid (s.model pr) := by
  rcases s.shape pr with ⟨a,b,c,_⟩|t
  · exact .inl ⟨a,b,c⟩
  · exact .inr ⟨_,t⟩

def fields (nodes links : Indices) (slots : Array (Option Value)) (allocated : Bool) :=
  [Value.owner nodes.id_ nodes.table,.indexed 0 slots,.owner links.id_ links.table,.word (root allocated).toUInt64,
    .word (top allocated),.word 0,.word 0,.word 0]

def image (nodes links : Indices) (slots : Array (Option Value)) (allocated : Bool) :=
  Value.record (fields nodes links slots allocated)

theorem object (s : Storage) (pr : StructuralKeys.Plan) :
    (s.model pr).object = image s.nodes s.links s.slots.cells s.allocated := rfl

end Vacancy

end ViveProofs.Libraries.BTree
