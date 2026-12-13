-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Delimited
import Vive.Source.Signature.Types
import Vive.Analysis.NameIndex

namespace Vive.Source.Signature

/-- A formal with no declared type takes the first non-vacant annotation
    for its name, looking in the success exit before the refusal exit. -/
abbrev declaredType (s : Signature) (f : Formal) := f.type <|> s.resultType f.name

/-- Share result annotations across the slots read from one signature. -/
abbrev withTypes (s : Signature) (visit : (Formal → Option String) → α) : α :=
  visit s.declaredType

private def annotation (token : String) : Option (String × String) :=
  match splitFields token ':' with
  | [name,ty] => if ty == "vacant" then none else some (name,ty)
  | _ => none

private def index (s : Signature) :=
  Analysis.NameIndex.first Prod.fst ((s.ok.fields ++ s.err.fields).filterMap annotation)

private theorem lookup (s : Signature) (name : String) :
    ((index s).get name).map Prod.snd = s.resultType name := by
  unfold index Analysis.NameIndex.first resultType
  generalize s.ok.fields ++ s.err.fields = xs
  dsimp only
  induction xs with
  | nil => rfl
  | cons tok xs ih =>
    simp only [List.filterMap_cons,List.findSome?_cons,annotation,splitFields]
    generalize tok.splitOn ":" = parts
    match parts with
    | [key,ty] => by_cases vacant : ty = "vacant" <;> by_cases same : key = name <;> simp_all
    | [] | [_] | _::_::_::_ => exact ih

/-- Explicitly typed frames need no lookup. A single bare slot needs
    one search. Delay the table itself so specializing the lookup
    function cannot move its construction inside the per-slot loop. -/
@[noinline] private def delayed (s : Signature) := Thunk.mk fun _ =>
  let bare := s.entry.countP fun
    | .slot f => f.type.isNone
    | _ => false
  if bare ≤ 1 then none else some (index s)

@[inline] private def withIndex (s : Signature) (visit : (Formal → Option String) → α) : α :=
  let types := delayed s
  visit fun f => f.type <|> match types.get with
    | none => s.resultType f.name
    | some table => (table.get f.name).map Prod.snd

@[csimp] private theorem withTypes_eq : @withTypes = @withIndex := by
  funext α s visit
  apply congrArg visit
  funext f
  simp only [declaredType,delayed,Thunk.get]
  generalize List.countP _ s.entry = bare
  by_cases single : bare ≤ 1 <;> simp [single,lookup]

/-- Both exits use the entry names. Delay lookup until a mask
    names a bare slot. For singleton masks, search directly. -/
@[noinline] private def inputs (s : Signature) : Thunk (Analysis.NameIndex (Option Formal)) :=
  Thunk.mk fun _ =>
    let fs := s.formals
    if s.ok.fields.tail.isEmpty && s.err.fields.tail.isEmpty then ⟨fun name => fs.find? (·.name == name)⟩
    else Analysis.NameIndex.first Formal.name fs

/-- Preserve the explicit type of a flow-typed location and every grant. -/
def exitField (lookup : String → Option String) (token : String) :=
  if token.contains ':' || hasMarker token '@' || hasMarker token '%' then token
  else (lookup token).elim token (fun ty => token ++ ":" ++ ty)

def exitFields (s : Signature) (e : Exit) (lookup : String → Option String) :=
  (e.tokens s.entry).map (exitField lookup)

def masks (s : Signature) (typeOf : Formal → Option String) :=
  let index := inputs s
  let lookup := fun name => (index.get.get name).bind typeOf
  (s.exitFields s.ok lookup, s.exitFields s.err lookup)

end Vive.Source.Signature
