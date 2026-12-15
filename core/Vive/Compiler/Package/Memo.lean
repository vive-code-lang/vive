-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Frames
import Vive.Compiler.Package.Image
import Vive.Compiler.Correspondence.ProviderEquality
import Vive.Compiler.Package.Product
import Vive.JsonOutput

/-! Reuse checked frames by their normalized inputs and record definitions. -/
namespace Vive.Compiler.Package
open scoped InstructionCodec
open Core Lean

def InputKey.record (r : Record) : Record :=
  {r with fields := r.fields.map fun (f : Field) => {f with location := none}}

def InputKey.recordText (r : Record) := JsonOutput.document (toJson (InputKey.record r))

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
      let term := InputKey.recordText r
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
  let d := b.decl
  guard (!d.locals.any (·.byteLiteral.isSome))
  return Json.arr #[toJson d.location, toJson d.sourceSlots, toJson d.isPrivate,
    toJson b.excludesExplicitFault, toJson (d.tabulate.map (·.location)),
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
  | row@{location := "", content, issuers} => if issuers.isEmpty then toJson content.words else toJson row
  | row => toJson row

def InputKey.slot : Core.Slot → Json
  | {name, ty, brand, live} =>
    let row := #[toJson name, toJson ty, toJson live]
    .arr (brand.elim row fun b => row ++ #[toJson b.frame, toJson b.index, toJson b.owner])
  | s => toJson s

/-- A plain memo header omits only fields fixed by the defaults below.
    Other headers use the full declaration codec. -/
def InputKey.header : Proc → Json
  | {name,sourceName,params,args := [],locals := [],yes,no,labels,body := ⟨[]⟩,location,origin,issuedIn,
     valueInputs,takenInputs?,requiredReadOnly,stagedResults,spawn?,capabilities} =>
    .arr #[toJson name,toJson sourceName,toJson params,toJson yes,toJson no,toJson labels,toJson location,
       toJson origin,toJson issuedIn,toJson valueInputs,toJson takenInputs?,toJson requiredReadOnly,
       toJson stagedResults,toJson spawn?,toJson capabilities]
  | d => toJson d

def InputKey.procedure (d : Proc) : Json :=
  .arr #[header {d with body := #[], args := [], locals := []},
    .arr (d.body.map line), .arr (d.args.toArray.map slot), .arr (d.locals.toArray.map slot)]

/-- Value inputs and staged results identify the body-visible slots
    in the declaration after placement and loan cleanup. -/
def InputKey.logical (k : Admission.Inputs) : Json :=
  let n := InputKey.normalized k
  letI : ToJson Proc := ⟨InputKey.procedure⟩
  Json.mkObj [("decl",InputKey.procedure n.decl),
    ("code",toJson n.code), ("calls",toJson n.calls),
    ("records",toJson (k.records.map (·.name))), ("preserved",toJson n.preserved)]

deriving instance DecidableEq for Admission.Inputs

def InputKey.encode : InputKey → String
  | .fresh input => JsonOutput.document (InputKey.logical input)
  | .stored bytes => bytes

/-- Compare typed inputs in memory. Only a disk snapshot needs the encoding.
    The record catalog is checked separately by `Saved.matches`. -/
def InputKey.agrees (old : InputKey) (current : Admission.Inputs) : Bool :=
  match old with
  | .fresh before => decide (InputKey.normalized before = InputKey.normalized current)
  | .stored bytes => bytes == (InputKey.fresh current).encode

def packageMemo (issuer : Admission.Issuer) (saved : Saved) : Admission.Memo :=
  {toIssuer := issuer, restore := fun key calls => do
    let old ← saved.frames[key.decl.name]?
    guard (saved.matches old.key key.records && old.key.agrees key)
    return old.toSavedFrame.open key.decl key.code calls}

def cacheEntry (saved : Saved) (row : Admission.Row)
    (frame := SavedFrame.capture row.member.checked) : String × Previous :=
  let q := row.member.checked
  let input := row.inputs
  let key := if row.reused then saved.frames[input.decl.name]!.key else
    .fresh input
  (q.decl.name, (⟨frame,key⟩ : Previous))

end Vive.Compiler.Package
