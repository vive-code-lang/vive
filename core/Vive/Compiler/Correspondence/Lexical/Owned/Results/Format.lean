-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.HostValues.Model
import Vive.Compiler.Correspondence.Lexical.Alternatives

/-!
# Declared value shapes in a public role vector

A field may be a constrained word, a nominal carrier or a packed
record. A row describes all required fields of one alternative.
A format admits one of its rows. A profile gives one format for
each parameter or result. The nominal interpretation is supplied
by the client, and remains arbitrary in the lexical theorems.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

abbrev Nominal := Surface.Ty → Value → Prop

inductive Kind where
  | word (bounds : Domain)
  | packed (size : Nat)
  | host (decls : HostValues.Catalog) (ty : HostValues.Form)
  | nominal (ty : Surface.Ty)
  | vacant
  deriving DecidableEq, Repr, Inhabited

def Kind.holds (s : Kind) (owner : Nominal) (v : Option Value) : Prop :=
  match s with
  | .word d => ∃ w, v = some (Value.word w) ∧ d.contains w
  | .packed n => ∃ fields, v = some (Value.record fields) ∧ fields.length = n
  | .host decls t => ∃ x, v = some x ∧ HostValues.Holds decls t x
  | .nominal t => ∃ x, v = some x ∧ owner t x
  | .vacant => v = none

structure Fact (α : Type) where
  term : α
  kind : Kind
  deriving Repr, Inhabited, DecidableEq

abbrev Clause α := List (Fact α)
abbrev Format α := List (Clause α)
abbrev Profile α := List (Format α)

def Fact.holds (f : Fact α) (owner : Nominal) (read : α → Option Value) := f.kind.holds owner (read f.term)
def Clause.holds (fs : Clause α) (owner : Nominal) (read : α → Option Value) := ∀ f ∈ fs, f.holds owner read
def Format.holds (fmt : Format α) (owner : Nominal) (read : α → Option Value) := ∃ fs ∈ fmt, fs.holds owner read
def Profile.holds (p : Profile α) (owner : Nominal) (read : α → Option Value) := ∀ fmt ∈ p, fmt.holds owner read

def Fact.place (f : Fact α) (g : α → β) : Fact β := ⟨g f.term,f.kind⟩
def Clause.place (c : Clause α) (g : α → β) := c.map (·.place g)
def Format.place (fmt : Format α) (g : α → β) := fmt.map (·.place g)
def Profile.place (p : Profile α) (g : α → β) := p.map (·.place g)

@[simp] theorem Fact.placed (f : Fact α) (g : α → β) {read : β → Option Value} :
    (f.place g).holds owner read ↔ f.holds owner (read ∘ g) := by rfl

@[simp] theorem Clause.placed (c : Clause α) (g : α → β) {read : β → Option Value} :
    Clause.holds (c.place g) owner read ↔ c.holds owner (read ∘ g) := by simp [Clause.holds,Clause.place]

@[simp] theorem Format.placed (fmt : Format α) (g : α → β) {read : β → Option Value} :
    Format.holds (fmt.place g) owner read ↔ fmt.holds owner (read ∘ g) := by
  constructor
  · rintro ⟨_,h,ok⟩
    obtain ⟨fs,member,rfl⟩ := List.mem_map.mp h
    exact ⟨fs,member,(Clause.placed fs g).mp ok⟩
  · rintro ⟨fs,member,ok⟩
    exact ⟨fs.place g,List.mem_map.mpr ⟨_,member,rfl⟩,(Clause.placed fs g).mpr ok⟩

@[simp] theorem Profile.placed (p : Profile α) (g : α → β) {read : β → Option Value} :
    Profile.holds (p.place g) owner read ↔ p.holds owner (read ∘ g) := by simp [Profile.holds,Profile.place]

def Format.only (at_ : α) (kind : Kind) : Format α := [[⟨at_,kind⟩]]
def Format.both (a b : Format α) : Format α := a.flatMap fun xs => b.map fun ys => xs ++ ys

@[simp] theorem Format.only_iff (t : α) (k : Kind) {read : α → Option Value} : (Format.only t k).holds owner read ↔ k.holds owner (read t) := by
  simp [Format.holds,Format.only,Clause.holds,Fact.holds]

@[simp] theorem Clause.append (xs ys : Clause α) {read : α → Option Value} :
    Clause.holds (xs ++ ys) owner read ↔ xs.holds owner read ∧ ys.holds owner read := by
  simp only [Clause.holds,List.forall_mem_append]

@[simp] theorem Format.both_iff (a b : Format α) {read : α → Option Value} :
    (a.both b).holds owner read ↔ a.holds owner read ∧ b.holds owner read := by
  constructor
  · rintro ⟨row,h,good⟩
    obtain ⟨l,left,mem⟩ := List.mem_flatMap.mp h
    obtain ⟨r,right,rfl⟩ := List.mem_map.mp mem
    obtain ⟨x,y⟩ := (Clause.append _ _).mp good
    exact ⟨⟨l,left,x⟩,⟨r,right,y⟩⟩
  · rintro ⟨⟨l,left,x⟩,⟨r,right,y⟩⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨l,left,List.mem_map.mpr ⟨r,right,rfl⟩⟩,(Clause.append _ _).mpr ⟨x,y⟩⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Results
