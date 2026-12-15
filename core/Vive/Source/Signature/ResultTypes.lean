-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.Types
import Vive.Analysis.NameIndex

namespace Vive.Source.Signature

/-- A formal with no declared type takes the first non-vacant annotation
    for its name, looking in the success exit before the refusal exit. -/
abbrev declaredType (s : Signature) (f : Formal) := f.type <|> s.resultType f.name

/-- Share result annotations across the slots read from one signature. -/
abbrev withTypes (s : Signature) (visit : (Formal → Option String) → α) : α :=
  visit s.declaredType

private def index (s : Signature) :=
  Analysis.Associations.table ((s.ok.fields ++ s.err.fields).filterMap Exit.annotation)

private theorem lookup (s : Signature) (name : String) :
    (index s)[name]? = s.resultType name := by
  simp only [index,Analysis.Associations.lookup_table,List.lookup_eq_findSome?,resultType,
    ←List.head?_filterMap,List.filterMap_filterMap]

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
    | some table => table[f.name]?

@[csimp] private theorem withTypes_eq : @withTypes = @withIndex := by
  funext α s visit
  apply congrArg visit
  funext f
  simp only [declaredType,delayed,Thunk.get]
  generalize List.countP _ s.entry = bare
  by_cases single : bare ≤ 1 <;> simp [single,lookup]

/-- Explicit exit fields use the entry names. Inherited fields need no lookup. -/
@[noinline] private def inputs (s : Signature) : Thunk (Analysis.NameIndex (Option Formal)) :=
  Thunk.mk fun _ =>
    let fs := s.formals
    if s.ok.fields.tail.isEmpty && s.err.fields.tail.isEmpty then ⟨fun name => fs.find? (·.name == name)⟩
    else Analysis.NameIndex.first Formal.name fs

/-- Only a live slot can return a value or carry a loan. -/
def liveSlot? (token : String) :=
  if hasMarker token '@' || hasMarker token '%' then none else
    (slotField? token (complete := false)).filter (·.2 != some "vacant")

/-- A written storage type inherits the entry loan. An earlier
    success annotation may also supply the origin on refusal. -/
@[inline] def exitType (typeOf : Formal → Option String) (earlier : Bool) (f : Formal) (written : Option String) :=
  match written with
  | none => typeOf f
  | some ty =>
    let declared := if earlier then typeOf f else f.type
    match declared with
    | none => written
    | some full =>
      if ty == full || !full.contains '@' || ty.contains '@' then written
      else some (ty ++ full.dropWhile (· != '@'))

def exitField (lookup : String → Option String → Option String) (token : String) :=
  if token.contains '@' then token else
  match liveSlot? token with
  | none => token
  | some (name,written) =>
    let ty := lookup name written
    if ty == written then token else ty.elim token (fun t => name ++ ":" ++ t)

private def mayInheritLoan (s : Signature) : Bool :=
  s.entry.any (fun | .slot f => f.type.any (·.contains '@') | _ => false) ||
    s.ok.fields.any (·.contains '@')

def exitFields (s : Signature) (e : Exit) (lookup : String → Option String → Option String) :=
  if e.fields.isEmpty || (e.fields.all (·.contains ':') && !mayInheritLoan s) then e.tokens s.entry
  else ({e with fields := e.fields.map (exitField lookup)} : Exit).tokens s.entry

def masks (s : Signature) (typeOf : Formal → Option String) :=
  let index := inputs s
  let lookup := fun earlier name written =>
    (index.get.get name).bind fun f => exitType typeOf earlier f written
  let ok := s.exitFields s.ok (lookup false)
  (ok,if s.err = s.ok then ok else s.exitFields s.err (lookup (!s.ok.fields.isEmpty)))

end Vive.Source.Signature

namespace Vive.Source.Exit

/-- The mask retains detached inputs, inherited live inputs and the same
    named live slots used to bind results. Share the names across the frame. -/
@[inline] def withLive (e : Exit) (read : (Formal → Bool) → α) :=
  let names := e.fields.filterMap fun t => (Signature.liveSlot? t).map Prod.fst
  Analysis.withMembers names.length names fun contains =>
    read fun f => f.byValue || (e.inheritEntry && f.live) || contains f.name

abbrev occupied (e : Exit) := e.withLive id

end Vive.Source.Exit
