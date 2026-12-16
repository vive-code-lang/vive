-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Navigation.Scope

/-! A complete visible name wins. For each remaining component, a visible field
    takes precedence, then a selected child or resident, then a qualified name. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Navigation
open Vive.Editor

/-- Specialization preserves the original field's reference identity. -/
theorem field_site (idx : Index) (receiver : Option Vive.Core.Ty) (field : Symbol) :
    (idx.memberView receiver field).location = field.location ∧
    (idx.memberView receiver field).target = field.target := by
  unfold Index.memberView
  dsimp only
  split <;> exact ⟨rfl,rfl⟩

def visibleField (s : Symbol) (key : String) :=
  s.typeName != "bytes" || !builtinByteMember (s.placeType?.getD .bytes) key

def stored (idx : Index) (owner : Option Symbol) (key : String) : Option Symbol := do
  let s ← owner
  let field ← (← idx.fields[s.typeName]?)[key]?
  guard (visibleField s key)
  return idx.memberView s.placeType? field

def projectedField (idx : Index) (owner : Option Symbol) (key : String) :=
  (owner.bind (·.placeType?)).bind fun receiver => do
    let ty ← idx.selectedParent? receiver key
    let f ← (← idx.fields[recordName ty]?)[key]?
    guard (recordName ty != "bytes" || !builtinByteMember ty key)
    return idx.memberView (some ty) f

theorem selected_site (h : projectedField idx owner key = some s) :
    ∃ receiver ty fields f, owner.bind (·.placeType?) = some receiver ∧
      idx.selectedParent? receiver key = some ty ∧ idx.fields[recordName ty]? = some fields ∧
      fields[key]? = some f ∧ s.location = f.location ∧ s.target = f.target := by
  obtain ⟨receiver,declared,hit⟩ := Option.bind_eq_some.mp h
  obtain ⟨ty,source,hit⟩ := Option.bind_eq_some.mp hit
  obtain ⟨fields,record_,hit⟩ := Option.bind_eq_some.mp hit
  obtain ⟨f,member,view⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_,_,view⟩ := Option.bind_eq_some.mp view
  cases Option.some.inj view
  exact ⟨receiver,ty,fields,f,declared,source,record_,member,field_site ..⟩

inductive Projection (idx : Index) (visible : SymbolLookup) : String → Option Symbol → List String → Symbol → Prop
  | self : Projection idx visible path (some s) [] s
  | field (allowed : visibleField s key) (type : idx.fields[s.typeName]? = some record_) (member : record_[key]? = some n)
      (more : Projection idx visible (path ++ "." ++ key) (some (idx.memberView s.placeType? n)) rest result) :
      Projection idx visible path (some s) (key :: rest) result
  | projected (missing : stored idx owner key = none) (hit : projectedField idx owner key = some n)
      (more : Projection idx visible (path ++ "." ++ key) (some n) rest result) :
      Projection idx visible path owner (key :: rest) result
  | lexical (missing : stored idx owner key = none) (absent : projectedField idx owner key = none)
      (more : Projection idx visible (path ++ "." ++ key) (visible (path ++ "." ++ key)) rest result) :
      Projection idx visible path owner (key :: rest) result

private abbrev Place := MProd (Option Symbol) String

private def step (idx : Index) (env : SymbolLookup) (key : String) (cursor : Place) : Option (ForInStep Place) :=
  let path := cursor.snd ++ "." ++ key
  some (.yield ⟨stored idx cursor.fst key <|> projectedField idx cursor.fst key <|> env path, path⟩)

private theorem chain (idx : Index) (env : SymbolLookup) (keys : List String) (path : String) (owner : Option Symbol) :
    (forIn keys ⟨owner,path⟩ (step idx env)).bind (·.fst) = some t ↔ Projection idx env path owner keys t := by
  induction keys generalizing path owner with
  | nil =>
    change owner = some t ↔ _
    exact ⟨fun h => by subst owner; exact .self, fun h => by cases h; rfl⟩
  | cons key keys ih =>
    rw [List.forIn_cons]
    let next := path ++ "." ++ key
    change (forIn keys ⟨stored idx owner key <|> projectedField idx owner key <|> env next,next⟩ (step idx env)).bind (·.fst) = some t ↔ _
    rw [ih]
    constructor
    · intro more
      cases hit : stored idx owner key with
      | none =>
        cases found : projectedField idx owner key with
        | none => exact .lexical hit found (by simpa [hit,found] using more)
        | some n => exact .projected hit found (by simpa [hit,found] using more)
      | some n =>
        rw [hit] at more
        obtain ⟨s,rfl,lookup⟩ := Option.bind_eq_some.mp hit
        obtain ⟨record_,ty,found⟩ := Option.bind_eq_some.mp lookup
        obtain ⟨field,member,view⟩ := Option.bind_eq_some.mp found
        obtain ⟨_,passed,view⟩ := Option.bind_eq_some.mp view
        have allowed : visibleField s key := by simpa [guard, failure] using passed
        cases Option.some.inj view
        exact .field allowed ty member more
    · intro h
      cases h with
      | field allowed ty member more => simpa [stored,allowed,ty,member] using more
      | projected missing hit more => simpa [missing,hit] using more
      | lexical missing absent more => simpa [missing,absent] using more

def Member (i : Index) (visible : SymbolLookup) (name : String) (s : Symbol) :=
  visible name = some s ∨ (visible name = none ∧ ∃ base fields, name.splitOn "." = base :: fields ∧
    Projection i visible base (visible base) fields s)

theorem member_iff (i : Index) (env : SymbolLookup) : i.lookup? env key = some s ↔ Member i env key s := by
  unfold Index.lookup? Member
  cases hit : env key with
  | some local_ => simp
  | none =>
    cases split_ : key.splitOn "." with
    | nil => simp
    | cons first xs =>
      change (forIn xs ⟨env first,first⟩ (step i env)).bind (·.fst) = some s ↔ _
      rw [chain]
      simp [and_assoc,exists_and_left]

end Navigation
end ViveProofs.Diagnostics.Editor
