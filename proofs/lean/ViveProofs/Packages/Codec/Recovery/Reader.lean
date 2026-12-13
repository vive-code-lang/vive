-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Memo.Frame

namespace ViveProofs.Packages.Codec.Recovery
open Lean (Json ToJson FromJson fromJson? toJson)
open Vive.Core

open Vive.Compiler.Package (Body SavedFrame)
open Vive.Compiler.Package.MemoFile (decode)
open scoped Vive.Compiler.Package.WordCodec

open Vive.Compiler.Package (InputKey)

def readRow (j : Json) : Result Line :=
  if j.getArr?.isOk then do return {location := "", content := .text (← fromJson? j)}
  else fromJson? j

def readSlot (j : Json) : Result Slot :=
  match j with
  | .arr _ => do
    let get := j.getArrVal?
    let brand : Option IR.FieldIdentity ← match get 3 with
      | .error _ => pure none
      | .ok frame => do pure (some ⟨← fromJson? frame, ← get 4 >>= fromJson?, ← get 5 >>= fromJson?⟩)
    return {name := ← get 0 >>= fromJson?, ty := ← get 1 >>= fromJson?, live := ← get 2 >>= fromJson?, brand}
  | _ => fromJson? j

def readHeader (j : Json) : Result Proc :=
  if j.getArr?.isOk then do
    let get := j.getArrVal?
    return {name := ← get 0 >>= fromJson?, sourceName := ← get 1 >>= fromJson?, params := ← get 2 >>= fromJson?,
            args := [], locals := [], body := #[], yes := ← get 3 >>= fromJson?, no := ← get 4 >>= fromJson?,
            labels := ← get 5 >>= fromJson?, location := ← get 6 >>= fromJson?, origin := ← get 7 >>= fromJson?,
            issuedIn := ← get 8 >>= fromJson?, valueInputs := ← get 9 >>= fromJson?, takenInputs? := ← get 10 >>= fromJson?,
            requiredReadOnly := ← get 11 >>= fromJson?, stagedResults := ← get 12 >>= fromJson?,
            spawn? := ← get 13 >>= fromJson?, capabilities := ← get 14 >>= fromJson?}
  else fromJson? j

/-- The body and its callees share the key reader for compact or
    attributed headers, rows and slots. -/
def KeyProc := Proc

instance : ToJson KeyProc := ⟨InputKey.procedure⟩
instance : FromJson KeyProc where
  fromJson? j := do
    let h ← j.getArrVal? 0 >>= readHeader
    let rows ← j.getArrVal? 1 >>= Json.getArr? >>= Array.mapM readRow
    let args ← j.getArrVal? 2 >>= Json.getArr? >>= Array.mapM readSlot
    let locals ← j.getArrVal? 3 >>= Json.getArr? >>= Array.mapM readSlot
    return procedure {h with body := rows, args := args.toList, locals := locals.toList}

/-- Fields of the admission key needed to reconstruct physical code. -/
structure Inputs where
  decl : KeyProc
  code : Array Instr
  calls : List (KeyProc × Bool)
  deriving ToJson,FromJson

/-- The complementary positions and final modifiers in a memo header. -/
structure Details where
  location : String
  sourceSlots : List (String × String)
  hidden : Bool
  fault : Bool
  table : Option String
  slots : List (Option String)
  sites : Array String

def Details.decode (j : Json) : Result Details := do
  let get := j.getArrVal?
  return ⟨← get 0 >>= fromJson?, ← get 1 >>= fromJson?, ← get 2 >>= fromJson?, ← get 3 >>= fromJson?,
          ← get 4 >>= fromJson?, ← get 5 >>= fromJson?, ← get 6 >>= fromJson?⟩

def slots (originals : List Slot) (positions : List (Option String)) :=
  originals.zipWith (fun s site => {s with location := site}) positions

def sites (originals : Array Line) (positions : Array String) :=
  (originals.toList.zipWith (fun l site => {l with location := site}) positions.toList).toArray

def restoreLocations (p : Proc) (d : Details) : Proc :=
  {p with
    location := d.location, sourceSlots := d.sourceSlots,
    args := slots p.args d.slots,
    locals := slots p.locals (d.slots.drop p.args.length),
    body := sites p.body d.sites,
    tabulate := p.tabulate.map fun t => {t with location := d.table.getD ""}}

def Inputs.signatures (k : Inputs) := SSA.signatures (k.calls.map Prod.fst)

def build (k : Inputs) (d : Details) (f : SavedFrame) : Body :=
  let decl := restoreLocations k.decl d
  let code := (SSA.build decl k.code k.signatures).frame
  ⟨f,{decl with isPrivate := d.hidden},code,d.fault⟩

/-- Rebuild a typed package body from its two memo lines alone.
    The second line supplies the unallocated code and the observed
    call headers. The first supplies retained locations and frame facts. -/
def materialize (header key : String) : Result (String × Body) := do
  let (name,frame,some j) ← decode header | throw "missing body metadata"
  let attributes ← Details.decode j
  let inputs ← Text.read (α := Inputs) key
  return (name,build inputs attributes frame)

end ViveProofs.Packages.Codec.Recovery
