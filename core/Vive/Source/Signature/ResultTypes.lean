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

/-- Inherited entries carry their own type. Delay the input lookup until
    an exit names a slot without spelling its type. -/
private abbrev inputIndex (s : Signature) (_ : Exit) :=
  Thunk.mk fun _ => Analysis.NameIndex.first Formal.name s.formals

private def findInput (s : Signature) (token : String) :=
  s.entry.findSome? fun
    | .slot f => if f.name == token then some f else none
    | _ => none

private theorem findInput_eq (s : Signature) (token : String) :
    findInput s token = s.formals.find? (·.name == token) := by
  unfold findInput formals
  generalize s.entry = fs
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f <;> try exact ih
    case slot f => by_cases same : f.name = token <;> simp_all

@[noinline] private def inputLookup (s : Signature) (e : Exit) : Thunk (Analysis.NameIndex (Option Formal)) :=
  Thunk.mk fun _ =>
    if e.fields.tail.isEmpty then ⟨findInput s⟩
    else Analysis.NameIndex.first Formal.name s.formals

@[csimp] private theorem inputIndex_eq : inputIndex = inputLookup := by
  funext s e
  have direct : findInput s = fun token => s.formals.find? (·.name == token) := funext (findInput_eq s)
  simp only [inputIndex,inputLookup,direct,Analysis.NameIndex.first,ite_self]

/-- A bare exit name inherits its formal's type. An explicit type describes
    the result of a flow-typed location. Omitted locations are vacant. -/
def exitFields (s : Signature) (e : Exit) : List String :=
  let formals := inputIndex s e
  (e.tokens s.entry).map fun token =>
    if token.contains ':' || hasMarker token '@' || hasMarker token '%' then token
    else match formals.get.get token with
      | some f => f.type.elim token (fun type => token ++ ":" ++ type)
      | none => token

end Vive.Source.Signature
