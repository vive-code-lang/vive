-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Headers
import Vive.C.Objects.Machine.References

namespace Vive.C.Objects
namespace Declarations

structure Fixed where
  name : String
  element : String
  count : Nat
  deriving DecidableEq, Repr

private def fixed (d : Declaration) : Option Fixed :=
  match d.form with
  | .array elem n => some ⟨d.name,elem,n⟩
  | _ => none

def unguarded (row : String) : Option Fixed := do
  guard (row.trim.startsWith "typedef")
  let (.array elem n,name) ← Parser.form (← Scalar.Lexer.tokenize row) | none
  return ⟨name,elem,n⟩

private def arrays (depth : Nat) : List String → List Fixed
  | [] => []
  | h::tail => (if depth = 0 then unguarded h else none).toList ++ arrays (level h depth) tail

/-- Private fixed arrays also have a wrapper with a declared element
    type and count. An array.fill assigns these elements by value. -/
structure Table where
  objects : Registry
  fixed : List Fixed
  refs : Thunk Machine.References

def prepare (headers : List String) : Table :=
  let objects := registry headers
  let private_ := headers.flatMap (fun text => arrays 0 (text.splitOn "\n"))
  ⟨objects,objects.filterMap fixed ++ private_,⟨fun _ => Machine.references headers⟩⟩

def Table.array (table : Table) (name : String) := table.fixed.find? (·.name == name)

private theorem seen (found : x ∈ arrays depth rows) : ∃ row ∈ rows, unguarded row = some x := by
  induction rows generalizing depth with
  | nil => cases found
  | cons h t ih =>
    rw [arrays,List.mem_append] at found
    rcases found with found | more
    · split at found
      · exact ⟨h,.head _,Option.mem_toList.mp found⟩
      · cases found
    · obtain ⟨row,at_,decl⟩ := ih more
      exact ⟨row,.tail _ at_,decl⟩

theorem array_source (h : (prepare headers).array name = some x) :
    (∃ d ∈ registry headers, d.name = x.name ∧ d.form = .array x.element x.count) ∨
    (∃ text ∈ headers, ∃ row ∈ text.splitOn "\n", unguarded row = some x) := by
  have all : x ∈ (prepare headers).fixed := List.mem_of_find?_eq_some h
  unfold prepare at all
  dsimp only at all
  rcases List.mem_append.mp all with known | private_
  · obtain ⟨d,at_,eq⟩ := List.mem_filterMap.mp known
    unfold fixed at eq
    split at eq <;> try contradiction
    cases eq
    exact .inl ⟨d,at_,rfl,by assumption⟩
  · obtain ⟨text,at_,hit⟩ := List.mem_flatMap.mp private_
    exact .inr ⟨text,at_,seen hit⟩

end Declarations

end Vive.C.Objects
