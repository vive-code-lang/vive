-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.Characters
import ViveProofs.Libraries.Authored.Catalog.TextViews
import Vive.Core.Reference.Library.UTF8.Characters.History

/-! The selected iterator opener and four indexed or unindexed
    methods emit exactly the original scalar sequence in a
    mixed-end history, keeping offsets relative to its original base. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Characters
open Reference.Library.UTF8.Characters
open Reference.Library
open Catalog.Characters (name)
variable (lib : Inventory files)
structure Family where
  start : Worker lib "utf8_str_chars" [] Catalog.TextViews.characters
  advance : (idx back : Bool) → Worker lib (name idx back) [] (Catalog.Characters.advance idx back)
def certify : Result (Family lib) := do
  let start ← Worker.read lib "utf8_str_chars" [] _
  let methods ← Worker.both fun idx => Worker.both fun back => Worker.read lib (name idx back) [] (Catalog.Characters.advance idx back)
  return ⟨start,methods⟩

variable {lib} (family : Family lib)
def each (family : Family lib) : Cursor → List Bool → Prop
  | _,[] => True
  | s,b::bs => (∀ idx, (family.advance idx b).runs (spec idx b s)) ∧ each family (s.next b) bs
theorem Family.runs (f : Family lib) (s : Cursor) (ds : List Bool) : each f s ds := by
  induction ds generalizing s with
  | nil => trivial
  | cons b bs ih => exact ⟨fun idx => (f.advance idx b).executes s,ih _⟩
structure Reads (s : Cursor) (ds : List Bool) : Prop where
  exact : each family s ds
  sequence : s.emitted false ds ++ (s.final ds).letters ++ (s.emitted true ds).reverse=s.letters
  remaining : (s.final ds).letters.length=s.letters.length-ds.length
  valid : UTF8.Clean (UTF8.next (data s.text) (s.final ds).lo) ((s.final ds).hi-(s.final ds).lo)
theorem Family.read (f : Family lib) (s : Cursor) (ds : List Bool) : Reads f s ds :=
  ⟨f.runs s ds,s.assemble ds,s.count ds,by simpa using (s.final ds).valid⟩
def original (r : Reference.Library.Collection.Input) (s : Cursor) :=
  s.text=r ∧ s.base=Reference.Library.Collection.index r UTF8.Views.Plan.left ∧
  s.lo=s.base ∧ s.hi=Reference.Library.Collection.index r UTF8.Views.Plan.right
theorem Family.iteration (f : Family lib) (v : UTF8.Views.Fits .string r) (clean : UTF8.Views.valid .string r) :
    ∃ s, original r s ∧ f.start.runs s.opened ∧ ∀ directions, Reads f s directions := by
  obtain ⟨s,v'⟩ := UTF8.Characters.start v clean
  refine ⟨s,v',?_,f.read s⟩
  rw [←s.open_ v'.2.2.1]
  exact f.start.executes _
end Characters

end ViveProofs.Libraries.Authored
