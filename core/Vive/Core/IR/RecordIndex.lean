-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
import Vive.Core.IR.Lookup
import Vive.Core.IR.Record

namespace Vive.Core

/-- A batch of record queries shares the first declaration of each name. -/
abbrev RecordIndex (rs : List Record) :=
  {get : String → Option Record // ∀ n, get n = rs.find? (·.name == n)}

abbrev RecordIndex.direct (rs : List Record) : RecordIndex rs :=
  ⟨findDecl? rs Record.name, findDecl?_eq rs Record.name⟩

@[noinline] def RecordIndex.prepare (rs : List Record) : Thunk (RecordIndex rs) :=
  Thunk.mk fun _ => ⟨(Analysis.NameIndex.first Record.name rs).get, fun _ => rfl⟩

private def slotRecord? : Ty → Option String
  | .named name _ => some name
  | .ref t | .slice t | .array _ t => slotRecord? t
  | _ => none

private def selected (keys : Std.HashSet String) (seen : Std.HashMap String Record) :
    List Record → Std.HashMap String Record
  | [] => seen
  | r :: rest =>
    if keys.isEmpty then seen
    else if keys.contains r.name then selected (keys.erase r.name) (seen.insert r.name r) rest
    else selected keys seen rest

private theorem lookup_selected :
    (selected keys seen rs)[n]? = ((if keys.contains n then rs.find? (·.name == n) else none) <|> seen[n]?) := by
  induction rs generalizing keys seen with
  | nil => simp [selected]
  | cons r rest ih =>
    by_cases empty : keys.isEmpty
    · simp [selected,empty,Std.HashSet.contains_of_isEmpty empty]
    by_cases r.name = n <;> subst_vars
    all_goals by_cases keys.contains r.name <;>
      simp [selected,List.find?_cons,Std.HashSet.contains_erase,Std.HashMap.getElem?_insert, *]

/-- Method slots share the first declaration of each product they mention.
    Once all are found, later names need no index entries. -/
def RecordIndex.forMethods (rs : List Record) (methods : List (String × MethodSlots)) : RecordIndex rs :=
  let keys : Std.HashSet String := methods.foldl (fun keys (_,slots) =>
    slots.foldl (fun keys s => (slotRecord? s.1).elim keys keys.insert) keys) {}
  let names := selected keys (.emptyWithCapacity keys.size) rs
  ⟨fun n => names[n]? <|> findDecl? rs Record.name n, by
    intro n
    simp only [names,findDecl?_eq,lookup_selected,Std.HashMap.getElem?_emptyWithCapacity]
    split <;> cases rs.find? (·.name == n) <;> rfl⟩

theorem RecordIndex.lookup_eq (index : RecordIndex rs) : index.val = findDecl? rs Record.name :=
  funext fun name => (index.property name).trans (findDecl?_eq rs Record.name name).symm

end Vive.Core
