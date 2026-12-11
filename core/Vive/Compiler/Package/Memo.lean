-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Image
import Vive.Compiler.Correspondence.ProviderEquality
import Vive.Core.Check.Admission

/-! Reuse checked frames by their normalized inputs and record definitions. -/
namespace Vive.Compiler.Package
open Core Lean

structure SavedFrame where
  unwind : Array (List Nat)
  occupied : FrameMasks
  forgets : List (Nat × Ty)
  deriving ToJson, FromJson, Inhabited

/-- A fresh snapshot can be reused directly in memory or streamed to disk.
    Disk readers compare the same normalized data without decoding old trees. -/
inductive InputKey where
  | fresh (inputs : Admission.Inputs)
  | stored (bytes : String)
  deriving Inhabited

structure Previous extends SavedFrame where
  key : InputKey
  deriving Inhabited

def InputKey.record (r : Record) : Record :=
  {r with fields := r.fields.map fun (f : Field) => {f with location := none}}

/-- Complete normalized declarations belonging to the persisted frames. -/
abbrev RecordTerms := List (String × String)

structure MemoSnapshot where
  rows : List (String × Previous) := []
  records : Option RecordTerms := none

structure Saved where
  frames : Std.HashMap String Previous := {}
  terms : Std.HashMap String (Thunk (String × Bool)) := {}

def MemoSnapshot.openRows (old : MemoSnapshot) (records : List Record) : Saved :=
  let terms := old.records.elim {} fun previous =>
    let prior := Std.HashMap.ofList previous
    Std.HashMap.ofList <| records.map fun r => (r.name, Thunk.mk fun _ =>
      let term := (toJson (InputKey.record r)).compress
      (term, prior[r.name]? == some term))
  ⟨.ofList old.rows, terms⟩

/-- Disk keys reference their package's immutable catalog. In memory, each
    key retains the actual records so entries can also be reused separately. -/
def Saved.matches (saved : Saved) (key : InputKey) (records : List Record) : Bool :=
  match key with
  | .stored _ => records.all fun r => saved.terms[r.name]?.any (·.get.2)
  | .fresh before => decide (before.records.map InputKey.record = records.map InputKey.record)

def Saved.catalog (saved : Saved) (rows : List Admission.Row) : RecordTerms := Id.run do
  if saved.terms.isEmpty then return []
  let mut names : Std.HashSet String := {}
  for row in rows do
    for r in row.inputs.records do names := names.insert r.name
  return names.toList.filterMap fun n => saved.terms[n]?.map fun term => (n, term.get.1)

/-- Complement of the normalized admission key for a restored source body.
    Frame facts come from the memo. Include locations erased below and the
    final privacy and fault refinements. Refresh can renumber byte literals. -/
def Body.details? (b : Body) : Option Json := do
  let ⟨d,_,_,_,_,excluded⟩ := b
  guard (!d.locals.any (·.byteLiteral.isSome))
  return Json.arr #[toJson d.location, toJson d.sourceSlots, toJson d.isPrivate,
    toJson excluded, toJson (d.tabulate.map (·.location)),
    toJson ((d.args ++ d.locals).map (·.location)), toJson (d.body.map (·.location))]

def InputKey.withoutLocations (d : Proc) : Proc :=
  let fields := fun (ss : List Slot) => ss.map fun s => {s with location := none}
  {d with
    location := "", sourceSlots := [], args := fields d.args, locals := fields d.locals
    body := d.body.map fun (l : Core.Line) => {l with location := ""}
    tabulate := d.tabulate.map fun (t : TableSpec) => {t with location := ""}}

/-- Remove locations and rewrite imported binder names. Whole record
    terms are checked separately and appear by name in the frame key. -/
def InputKey.normalized (k : Admission.Inputs) : Admission.Inputs :=
  let decl := InputKey.withoutLocations
  {k with
    decl := decl k.decl
    calls := k.calls.map fun (d,b) => (decl (clientSignature d),b)
    records := []}

/-- Normalized lines without attributes need only their words. The array and
    attributed object forms are distinct. -/
def InputKey.line : Core.Line → Json
  | {location := "", content} => toJson content.words
  | row => toJson row

def InputKey.slot : Core.Slot → Json
  | {name, ty, live} => Json.arr #[toJson name, toJson ty, toJson live]
  | s => toJson s

def InputKey.procedure (d : Proc) : Json :=
  .arr #[toJson {d with body := #[], args := [], locals := []},
    .arr (d.body.map line), .arr (d.args.toArray.map slot), .arr (d.locals.toArray.map slot)]

/-- Value inputs and staged results identify the body-visible slots
    in the declaration after placement and loan cleanup. -/
def InputKey.logical (k : Admission.Inputs) : Json :=
  let n := InputKey.normalized k
  Json.mkObj [("decl",InputKey.procedure n.decl),
    ("code",toJson n.code), ("calls",toJson n.calls),
    ("records",toJson (k.records.map (·.name))), ("preserved",toJson n.preserved)]

deriving instance DecidableEq for Admission.Inputs

def InputKey.encode : InputKey → String
  | .fresh input => (InputKey.logical input).compress
  | .stored bytes => bytes

/-- Compare typed inputs in memory. Only a disk snapshot needs the encoding.
    The record catalog is checked separately by `Saved.matches`. -/
def InputKey.agrees (old : InputKey) (current : Admission.Inputs) : Bool :=
  match old with
  | .fresh before => decide (InputKey.normalized before = InputKey.normalized current)
  | .stored bytes => bytes == (InputKey.logical current).compress

structure MemberReads where
  calls : List String
  records : List String
  deriving ToJson

structure AdmissionReport where
  image : Unit
  dependencies : List (String × MemberReads)
  checked : List String
  reused : List String
  reads : List String
  applications : List (String × List Ty)
  overrides : List (String × Option Ty)
  deriving ToJson

structure Product extends AdmissionReport where
  cache : List (String × Previous)
  recordTerms : RecordTerms

def packageMemo (identity : String) (saved : Saved)
    (refine : CheckedProc → Std.HashSet String → Result CheckedProc) : Admission.Memo :=
  {package := identity, refine, restore := fun key calls => do
    let old ← saved.frames[key.decl.name]?
    guard (saved.matches old.key key.records && old.key.agrees key)
    return {CheckedProc.ofCode key.decl key.code old.unwind old.occupied calls with implicitForgets := old.forgets}}

def cacheEntry (saved : Saved) (row : Admission.Row) : String × Previous :=
  let q := row.member.checked
  let input := row.inputs
  let key := if row.reused then saved.frames[input.decl.name]!.key else
    .fresh input
  (q.decl.name, (⟨⟨q.unwind,q.occupied,q.implicitForgets⟩,key⟩ : Previous))

end Vive.Compiler.Package
