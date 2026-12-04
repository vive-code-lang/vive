-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Keyed
import ViveProofs.Libraries.BTree.Capture

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree
open StructuralKeys (Plan)
open IndexedSort (Post)

structure Budget where
  mem : Memory
  policy : RunPolicy

def Budget.spec (x : Budget) (args : Slots) (post : Post) : Requirement := ⟨args,x.mem,x.policy,post⟩

def Budget.exact_ (x : Budget) (args : Slots) (ok : Bool) (out : Slots) (mem : Memory) :=
  x.spec args (StructuralKeys.Owned.output ok out mem)

theorem Budget.proved {mem : Memory} (x : Budget)
    (ran : ∃ cost, Returns p x.policy cost (Machine.frame q args) x.mem ok out mem) :
    (x.exact_ args ok out mem).run p q := by
  obtain ⟨cost,run_⟩ := ran
  exact ⟨cost,ok,out,mem,run_,rfl,rfl,rfl⟩

structure TreeAt (key : Plan) extends Budget where
  v : Arena
  z : Nat
  tree : Traversal.Shape v z
  order : v.projection = key

theorem TreeAt.valid (x : TreeAt k) : BTree.Valid x.v := by
  rcases x.tree with ⟨a,b,c,_⟩|t
  · exact .inl ⟨a,b,c⟩
  · exact .inr ⟨_,t⟩

def domain := "Valid degree-five tree whose strictly ordered pairs occupy unique sparse slots, with the declared key order"
def keep := "Preserves the complete tree, query and memory"
def absent := "No eligible key, with a vacant output"
def total := "Total for the stated input"
def alloc := "An allocation request is denied"
def once := "Visits each original pair exactly once through exhaustion"

structure Description where
  name : String
  input : String
  accept : String
  refuse : String
  frame : String

def reader {I : Type} {W : Checked → CheckedProc → Type} (info : Description) (model : I → Requirement)
    (read : ∀ p q, Option (W p q)) (proof : ∀ {p q}, W p q → ∀ r, (model r).run p q) :=
  relation info.name info.input info.accept info.refuse info.frame model fun p q =>
    (read p q).map fun w => ⟨proof w⟩

def keyed {I : Plan → Type} {W : Checked → CheckedProc → Plan → Type}
    (rs : List Record) (key : Ty) (info : Description) (model : Keyed.Model I)
    (read : ∀ p q k, Option (W p q k)) (proof : ∀ {p q k}, W p q k → ∀ x, (model k x).run p q) : Rule :=
  Keyed.make (rs:=rs) (ty:=key) info.name info.input info.accept info.refuse info.frame model fun p q => do
    let k ← StructuralKeys.infer rs .ordering p.procs.length key
    let w ← read p q k.val
    return Keyed.worker k.property (proof w)

end ViveProofs.Libraries.Authored.Catalog.Ordered
