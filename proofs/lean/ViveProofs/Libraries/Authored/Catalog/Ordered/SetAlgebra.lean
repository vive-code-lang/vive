-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Ordered.SetTest
import ViveProofs.Libraries.BTree.Algebra.Header

namespace ViveProofs.Libraries.Authored.Catalog.Ordered

open Vive.Core Reference Library BTree

namespace SetAlgebra

open BTree.Algebra
abbrev Input := SetTest.Input

structure Current (key : StructuralKeys.Plan) extends Input key where
  cursor : State
  valid : Good trees cursor

abbrev Source : Method → StructuralKeys.Plan → Type | .open_ _ => Input | _ => Current

def model : (op : Method) → Keyed.Model (Source op)
  | .open_ k => fun _ x =>
    x.toBudget.spec (Create.Public.args x.trees none) fun ok vals mem =>
      ∃ out, ok=out.isSome ∧ vals=Create.Public.args x.trees out ∧ Create.result x.trees k x.policy x.mem out mem
  | .next => fun _ x => x.toBudget.spec (Next.args x.trees x.cursor none) (Next.post x.trees x.cursor x.mem)
  | .size => fun _ x =>
    x.toBudget.spec (Hint.args x.trees x.cursor none) (Hint.post x.trees x.cursor x.mem (x.cursor.report x.trees).bounds)
  | .clone => fun _ x =>
    x.toBudget.spec (Clone.args x.trees x.cursor none) (Clone.post x.trees x.cursor (Clone.empty_ x.cursor) x.policy x.mem)

theorem applies (op : Method) (impl : op.Impl p q key) (x : Source op key) : (model op key x).run p q := by
  cases op with
  | open_ k =>
    have g : Create.Public.Layout p q k x.trees.a.projection := by rw [x.keyOrder];exact impl
    obtain ⟨n,out,mem,ran,spec⟩ := Create.Public.worker (pol:=x.policy) (m:=x.mem) x.trees k g
    exact ⟨n,_,_,mem,ran,out,rfl,rfl,spec⟩
  | next =>
    have g : Next.Layout p q x.trees.a.projection := by rw [x.keyOrder];exact impl
    obtain ⟨n,d,o,ran,spec⟩ := Next.worker (pol:=x.policy) (m:=x.mem) x.trees g x.valid
    exact ⟨n,_,_,_,ran,d,o,rfl,rfl,rfl,spec⟩
  | size =>
    obtain ⟨n,ran⟩ := Hint.worker (p:=p) (pol:=x.policy) (m:=x.mem) impl.down x.trees x.cursor x.valid
    exact ⟨n,_,_,_,ran,rfl,rfl,rfl⟩
  | clone =>
    obtain ⟨n,out,mem,ran,spec⟩ := Clone.worker (pol:=x.policy) (m:=x.mem) x.trees impl x.valid
    exact ⟨n,_,_,mem,ran,out,rfl,rfl,spec⟩

def info (op : Method) : Description :=
  let pre := "Two valid degree-five trees with the same structural key order"
  let valid := pre ++ ", plus a prepared pair of paths and counts for the chosen strategy"
  let frame := "Preserves both sets, releases the first path if the second allocation is denied"
  let claim := "BTree.Algebra."
  match op with
  | .open_ k => ⟨claim ++ "Create.Public.worker",pre,
      "Starts a cursor containing exactly the equivalence classes selected by " ++ (Method.open_ k).name,alloc,frame⟩
  | .next => ⟨claim ++ "Next.worker",valid,"Borrows the least pending key from its original set, removing exactly its equivalence class",
      "Exhaustion of the selected keys","Preserves both sets, their path allocations and memory"⟩
  | .clone => ⟨claim ++ "Clone.worker",valid,"Returns a separate cursor with the same remaining keys and bounds",alloc,frame⟩
  | .size => ⟨claim ++ "Hint.worker",valid,"Returns lower and upper bounds as words, exact in naturals when combined size fits",
      "Always returns","Preserves both sets, the cursor and memory"⟩

def rule (op : Method) (rs : List Record) (key : Ty) :=
  keyed rs key (info op) (model op) (fun p q k => op.read p q k) (applies op)

def registry (rs : List Record) : Registry := fun name types =>
  match types, methods.find? (·.name == name) with
  | key::_, some op => some (rule op rs key)
  | _,_ => none

end SetAlgebra

end ViveProofs.Libraries.Authored.Catalog.Ordered
