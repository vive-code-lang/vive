-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Claims
import Vive.Core.Reference.Library.WordVector.Model
import Vive.Core.Reference.Library.WordMap.Model
import Vive.Core.Reference.Library.WordDeque.Model
import Vive.Core.Reference.Library.WordDeque.Into.Model
import Vive.Core.Reference.Library.WordDeque.Drain.Model
import Vive.Core.Reference.Library.WordMap.Iteration.Model
import Vive.Core.Reference.Library.WordSet.Model

/-!
# Named collection representations and public positions

Each requirement identifies a public slot or one of its
fields and the library representation expected there. The
corresponding lexical profile is a conjunction of those
requirements. The empty list accepts every input.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned
open ViveProofs.Expressions.Resources (Meaning)
open Results (Nominal Contract Profile Place Agrees)
open Ownership.Divergence (Busy)
open Exact.Paths (Walk Move Focus Outside)

variable {src : Meaning} {owner : Nominal}

open Library.WordVector (Buffer)

def vector := "std.vector.Vector"
def ringModel := "std.deque.Deque"
def setModel := "std.hashset.Set"
def mapModel := "std.hashmap.Map"

def ringIterModel := "std.deque.IntoIter"
def ringDrainModel := "std.deque.Drain"
def tableIterModel := "std.hashmap.MapInto"
def tableDrainModel := "std.hashmap.Drain"

def wordVector (v : Value) := ∃ b : Buffer, b.Valid ∧ v = b.owner

def wordMap (v : Value) := ∃ t : Library.WordMap.Table, t.Valid ∧ v = t.owner

def wordDeque (v : Value) := ∃ t : Library.WordDeque.Ring, t.Valid ∧ v = t.owner

def wordSet (v : Value) := ∃ t : Library.WordSet.Table, t.Valid ∧ v = t.owner

def represented : Nominal
  | .named "std.vector.Vector",v => wordVector v
  | .named "std.deque.Deque",v => wordDeque v
  | .named "std.hashset.Set",v => wordSet v
  | .named "std.hashmap.Map",v => wordMap v
  | .named "std.deque.IntoIter",v => ∃ c : Library.WordDeque.Ring, c.Valid ∧ v = Library.WordDeque.Into.owned c
  | .named "std.deque.Drain",v => ∃ c : Library.WordDeque.Drain.Cursor, c.Valid ∧ v = Library.WordDeque.Drain.Cursor.owner c
  | .named "std.hashmap.MapInto",v => ∃ c : Library.WordMap.Iteration.Cursor, c.Ready ∧ v = (fun c => Library.WordMap.Iteration.Cursor.value c .into) c
  | .named "std.hashmap.Drain",v => ∃ c : Library.WordMap.Iteration.Cursor, c.Ready ∧ v = (fun c => Library.WordMap.Iteration.Cursor.value c .drain) c
  | _,_ => False

structure Requirement where
  place : Place
  model : String
  deriving DecidableEq, Repr

def Requirement.fact (r : Requirement) : Results.Fact Place :=
  ⟨r.place,if r.model = "word" then .word .word else .nominal (.named r.model)⟩

def shape (rs : List Requirement) : Shape := rs.map (fun r => [[r.fact]])

def Requirement.holds (r : Requirement) (xs : Slots) :=
  r.fact.holds represented (Place.read xs)

def Satisfies (rs : List Requirement) (xs : Slots) := ∀ r ∈ rs, r.holds xs

theorem agreed : Agrees (shape rs) represented xs ↔ Satisfies rs xs := by
  simp [Agrees,shape,Satisfies,Results.Profile.holds,Results.Format.holds,Results.Clause.holds,Results.Fact.holds,
    Requirement.fact,Results.Kind.holds,Requirement.holds]

def contains (name : String) (i : Nat) : Requirement := ⟨.slot i,name⟩

theorem holds_vector : (contains vector i).holds xs ↔ ∃ b : Buffer, b.Valid ∧ xs[i]! = some b.owner := by
  constructor
  · rintro ⟨_,hit,b,valid,rfl⟩
    exact ⟨b,valid,hit⟩
  · rintro ⟨b,valid,hit⟩
    exact ⟨b.owner,hit,b,valid,rfl⟩

theorem pair {xs : Slots} (size : xs.size = 2) (a : xs[0]! = x) (b : xs[1]! = y) : (xs : Slots) = #[x,y] := by
  apply Array.ext (by simp [size])
  intro i h _
  have either : i = 0 ∨ i = 1 := by omega
  rcases either with rfl | rfl
  · rw [getElem!_pos xs 0 h] at a
    exact a
  · rw [getElem!_pos xs 1 h] at b
    exact b

structure Offer (src : Meaning) (name : String) where
  contract : Contract
  implements : Implements src represented name contract

abbrev LibraryCheck := (src : Meaning) → (name : String) → Option (Offer src name)

end ViveProofs.Ownership.Termination.Models
