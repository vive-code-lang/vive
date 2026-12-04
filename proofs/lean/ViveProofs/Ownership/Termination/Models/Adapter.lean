-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Cells

/-!
# Converting a library execution model into a lexical offer

The incoming role profile decodes the supplied public slots
into a typed tuple. A library proof supplies a finite ordinary
run on that tuple and a typed result prefix. The declared
projection determines which resulting facts the caller sees.
The same result follows for every native oracle.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned
open ViveProofs.Expressions.Resources (Meaning)
open Results (Nominal Contract Profile Place Agrees)
open Ownership.Divergence (Busy)
open Exact.Paths (Walk Move Focus Outside)

variable {src : Meaning} {owner : Nominal}

structure Interface where
  args : Fields
  post : Bool → Fields

def Interface.contract (item : Interface) (pub : Exact.Projection) : Contract :=
  ⟨roles every 0 item.args,fun bit => roles pub.contains 0 (item.post bit)⟩

def Serves (g : Checked) (q : CheckedProc) (item : Interface) :=
  ∀ values policy m, ∃ (fuel : Nat) (b : Bool) (result : Data (item.post b)) (after_ : Memory),
    Library.Returns g policy fuel (Machine.frame q (encoded item.args values)) m b (encoded (item.post b) result) after_

private theorem public_ (p : Exact.Projection) (r : Library.Prefix (encoded fs vs) out) :
    Agrees (roles p.contains 0 fs) represented (p.project out) := by
  apply supply fs vs
  intro i x hit active
  simp only [Nat.zero_add] at active ⊢
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  have val : (encoded fs vs)[i]! = x := by simp [encoded,getElem!_def,hit]
  rw [Exact.Projection.slot,if_pos active,r.read i (by simpa [encoded] using bound),val]

theorem Serves.offers {item : Interface} (impl : Serves src.suppliers q item)
    (width : (src.program.contracts n).width = item.args.length)
    (lookup : Machine.findProc src.suppliers n = .ok q) (local_ : q.decl.nativeLeaf = none) :
    Implements src represented n (item.contract (src.program.contracts n).projection) := by
  intro args typed size
  obtain ⟨values,rfl⟩ := decode typed (size.trans width)
  apply implements lookup local_
  intro policy m
  obtain ⟨fuel,bit,vs,after_,out,ran,post⟩ := impl values policy m
  exact ⟨bit,out,after_,fuel,ran,public_ _ post⟩

structure Entry where
  io : Interface
  reader : (g : Checked) → (q : CheckedProc) → Option (PLift (Serves g q io))

def find (entries : List Entry) : LibraryCheck := fun src n => do
  match lookup : Machine.findProc src.suppliers n with
  | .error _ => none
  | .ok q =>
    if local_ : q.decl.nativeLeaf.isNone then
      for e in entries do
        if width : (src.program.contracts n).width = e.io.args.length then
          if let some ⟨proof⟩ := e.reader src.suppliers q then
            return ⟨e.io.contract (src.program.contracts n).projection,proof.offers width lookup (Option.isNone_iff_eq_none.mp local_)⟩
    none

end ViveProofs.Ownership.Termination.Models
