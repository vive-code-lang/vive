-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
import Vive.Core.IR.Lookup
import Vive.Core.IR.Record

namespace Vive.Core

/-- A batch of record queries shares the first declaration of each name. -/
abbrev RecordIndex (rs : List Record) :=
  {get : String → Option Record // ∀ n, get n = rs.find? (·.name == n)}

/-- Apply the name argument so the scan specializes to the record field. -/
abbrev RecordIndex.direct (rs : List Record) : RecordIndex rs :=
  ⟨fun n => findDecl? rs Record.name n, findDecl?_eq rs Record.name⟩

@[noinline] def RecordIndex.prepare (rs : List Record) : Thunk (RecordIndex rs) :=
  Thunk.mk fun _ => ⟨(Analysis.NameIndex.first Record.name rs).get, fun _ => rfl⟩

private def slotRecord? : Ty → Option String
  | .named name _ => some name
  | .ref t | .slice t | .array _ t => slotRecord? t
  | _ => none

private def selected (keys : Std.HashSet String) : List Record → List Record
  | [] => []
  | r :: rest =>
    if keys.isEmpty then []
    else if keys.contains r.name then r :: selected (keys.erase r.name) rest
    else selected keys rest

private theorem lookup_selected (rs : List Record) (keys : Std.HashSet String) (n : String) :
    (selected keys rs).find? (·.name == n) = if keys.contains n then rs.find? (·.name == n) else none := by
  induction rs generalizing keys with
  | nil => simp [selected]
  | cons r rest ih =>
    by_cases empty : keys.isEmpty
    · simp [selected,empty,Std.HashSet.contains_of_isEmpty empty]
    by_cases found : keys.contains r.name <;> by_cases same : (r.name == n) = true
    all_goals simp_all [selected,List.find?_cons,Std.HashSet.contains_erase]

/-- Method slots share the first declaration of each product they mention.
    Once all are found, later names need no index entries. -/
def RecordIndex.forMethods (rs : List Record) (methods : List (String × MethodSlots)) : RecordIndex rs :=
  let keys := Std.HashSet.ofList (methods.flatMap fun (_,slots) => slots.filterMap (slotRecord? ·.1))
  let names := Analysis.NameIndex.first Record.name (selected keys rs)
  ⟨fun n => names.get n <|> findDecl? rs Record.name n, by
    intro n
    simp only [names,Analysis.NameIndex.first,findDecl?_eq,lookup_selected]
    split <;> cases rs.find? (·.name == n) <;> rfl⟩

theorem RecordIndex.lookup_eq (index : RecordIndex rs) : index.val = findDecl? rs Record.name :=
  funext fun name => (index.property name).trans (findDecl?_eq rs Record.name name).symm

end Vive.Core
