-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Refinements
import ViveProofs.Packages.Refinements.Contract
import ViveProofs.Optimization.WordFacts.Physical.Arguments

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open Reference Optimization.WordFacts.Physical

def words (s : Slots) : Words := fun i => (readArg s (.reg i)).toOption

theorem gets : words s i = some x ↔ Has s i x := by
  cases h : readArg s (.reg i) <;> simp [words,Has,h,Except.toOption]

def Supplies (s : Slots) (args : Array Nat) (vs : Words) :=
  ∀ j i x, args[j]? = some i → vs j = some x → Has s i x

theorem Supplies.load (from_ : Supplies s args vs) (at_ : args[j]? = some i) (hit : vs j = some x) : Has s i x :=
  from_ j i x at_ hit

theorem into (prepared : prepareCall s ids windows = .ok (some (a,parents))) :
    Supplies s ids.toArray (words (entrySlots q a)) := by
  intro j i x at_ hit
  obtain ⟨k,get,seen⟩ := entry_value prepared (gets.mp hit)
  rw [List.getElem?_toArray,get] at at_
  cases at_
  exact seen

theorem result (q : CheckedProc) (s : Slots) : Supplies s (List.range q.decl.args.length).toArray (words s) := by
  intro j i x at_ hit
  simp only [List.getElem?_toArray] at at_
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
  rw [List.getElem_range] at eq
  exact eq ▸ gets.mp hit

def Sources (q : CheckedProc) (contracts : Refinement.Contracts) (pc : Nat) (s : Slots) :=
  ∀ i r x, Refinement.sourceRange q contracts pc i = some r → Has s i x → Fits r x

end ViveProofs.Packages.Refinements
