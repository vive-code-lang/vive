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

/-- A private record declares the types of its named members without
    making any claim about their offsets, size or alignment. -/
def privateRecord? (rows : List String) : Option (String × Form) := do
  let start ← rows.head?
  guard (start.startsWith "typedef struct " && start.endsWith "{")
  let lines := rows.take (rows.findIdx (·.startsWith "}") + 1)
  let (form@(.record ..),name) ← Parser.form (← Scalar.Lexer.tokenize (String.intercalate "\n" lines)) | none
  return (name,form)

/-- Private fixed arrays also have a wrapper with a declared element
    type and count. An array.fill assigns these elements by value. -/
structure Table where
  objects : Registry
  fixed : List Fixed
  refs : Thunk Machine.References
  records : Thunk (List (String × Form))

def prepare (headers : List String) : Table :=
  let starts := openings headers
  let objects := starts.filterMap declaration?
  let private_ := starts.filterMap (fun rows => rows.head?.bind unguarded)
  ⟨objects,objects.filterMap fixed ++ private_,⟨fun _ => Machine.references headers⟩,
    ⟨fun _ => starts.filterMap privateRecord?⟩⟩

def Table.form? (table : Table) (name : String) : Option Form :=
  if let some d := lookup table.objects name then some d.form
  else (table.records.get.find? (·.1 == name)).map Prod.snd

theorem form_source (h : (prepare headers).form? name = some form) :
    (∃ d ∈ registry headers, d.name = name ∧ d.form = form) ∨
    (∃ text ∈ headers, ∃ before rows, text.splitOn "\n" = before ++ rows ∧
      before.foldl (fun n s => level s n) 0 = 0 ∧ privateRecord? rows = some (name,form)) := by
  unfold Table.form? at h
  split at h
  · rename_i d hit
    have same := List.find?_some hit
    exact .inl ⟨d,List.mem_of_find?_eq_some hit,beq_iff_eq.mp same,Option.some.inj h⟩
  · obtain ⟨⟨key,f⟩,found,rfl⟩ := Option.map_eq_some'.mp h
    have same := List.find?_some found
    have eq : key = name := beq_iff_eq.mp same
    subst key
    have member : (name,f) ∈ (openings headers).filterMap privateRecord? := List.mem_of_find?_eq_some found
    obtain ⟨rows,src,hit⟩ := List.mem_filterMap.mp member
    obtain ⟨text,at_,pos⟩ := List.mem_flatMap.mp src
    obtain ⟨before,lines,top⟩ := topLevel_source pos
    exact .inr ⟨text,at_,before,rows,lines,top,hit⟩

def Table.array (table : Table) (name : String) := table.fixed.find? (·.name == name)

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
  · obtain ⟨rows,src,found⟩ := List.mem_filterMap.mp private_
    obtain ⟨text,at_,hit⟩ := List.mem_flatMap.mp src
    obtain ⟨before,eq,_⟩ := topLevel_source hit
    cases rows with
    | nil => cases found
    | cons row tail =>
      simp only [List.head?_cons,Option.some_bind] at found
      exact .inr ⟨text,at_,row,by rw [eq]; simp,found⟩

end Declarations

end Vive.C.Objects
