-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Vive.Core.IR.Declarations

namespace Vive.Source

structure ForeignBinding where
  procedure : Procedure
  target : Core.NativeLeaf
  mode : Core.ForeignMode
  callback : Option (String × List String)
  effect : Option (Bool × String)
  abi : Option String := none

namespace ForeignBinding

def readMode (d : Declaration) : Except String (Core.ForeignMode × List String) :=
  match d.words with
  | "foreign" :: "trusted" :: "nounwind" :: "noescape" :: "ambient" :: ws => pure (.noescape false true, ws)
  | "foreign" :: "trusted" :: "threadsafe" :: "nounwind" :: "noescape" :: "ambient" :: ws => pure (.noescape true true, ws)
  | "foreign" :: "trusted" :: "threadsafe" :: "nounwind" :: "noescape" :: ws => pure (Core.ForeignMode.noescape true, ws)
  | "foreign" :: "trusted" :: "threadsafe" :: "nounwind" :: ws => pure (.threadSafe, ws)
  | "foreign" :: "trusted" :: "transfer" :: "nounwind" :: ws => pure (.transport, ws)
  | "foreign" :: "trusted" :: "nounwind" :: "noescape" :: ws => pure (.noescape, ws)
  | "foreign" :: "trusted" :: "nounwind" :: ws => pure (.localCall, ws)
  | _ => d.header.problem "expected a trusted nounwind foreign contract"

def readTarget (site : Line) (abi symbol : String) : Except String Core.NativeLeaf :=
  match abi with
  | "c" => pure (Core.NativeLeaf.external symbol)
  | "vtable" => pure (.indirect symbol)
  | _ => site.problem "expected c SYMBOL, vtable MEMBER or region ADDRESS EXTENT"

def readCallback : List String → Option (String × List String) × List String
  | "via" :: target :: "bind" :: names :: rest => (some (target,names.splitOn ","),rest)
  | "via" :: target :: rest => (some (target,[]),rest)
  | rest => (none,rest)

def readEffect : List String → Option (Bool × String) × List String
  | "effect" :: spec :: rest => (some (false,spec),rest)
  | "nowait" :: spec :: rest => (some (true,spec),rest)
  | rest => (none,rest)

def readABI : List String → Option String × List String
  | "abi" :: spec :: rest => (some spec,rest)
  | rest => (none,rest)

end ForeignBinding

/-- The header index and body loader parse the same physical declaration. -/
def Declaration.readSignature (d : Declaration) (name : String) (cold : Bool) (words : List String) :
    Except String Procedure := do
  let frame ← (Signature.parse words).mapError fun e => s!"{d.header.location}: {name}: {e}"
  return ⟨name, frame, cold⟩

/-- Resolve the native target and the procedure frame used by ordinary callers. -/
def Declaration.foreignBinding (d : Declaration) : Except String ForeignBinding := do
  let (mode, words) ← ForeignBinding.readMode d
  let "proc" :: name :: kind :: first :: sig := words |
    d.header.problem "expected proc NAME and a native target followed by a frame signature"
  let read := fun sig => match d.procedure with
    | some p => pure p
    | none => d.readSignature name false sig
  if kind == "region" then
    unless mode == .noescape do d.header.problem "region requires nounwind noescape"
    let extent :: body := sig | d.header.problem "expected region ADDRESS EXTENT"
    let (callback,frame) := ForeignBinding.readCallback body
    return ⟨← read frame,.region first extent,mode,callback,none,none⟩
  let target ← ForeignBinding.readTarget d.header kind first
  let (callback,sig) := ForeignBinding.readCallback sig
  let (effect,sig) := ForeignBinding.readEffect sig
  let (abi,sig) := ForeignBinding.readABI sig
  return ⟨← read sig,target,mode,callback,effect,abi⟩

/-- A provider's callback target belongs to its defining lexical scope. -/
def Declaration.mapCallback (d : Declaration) (resolve : String → Except String String) : Except String Declaration := do
  let words := d.header.words
  if d.words.head? != some "foreign" then
    let pos := words.idxOf "dispose" + 1
    if words[pos]? == some "via" && pos + 1 < words.length then
      let target ← resolve words[pos+1]!
      return {d with header := {d.header with content := .text (words.set (pos+1) target)}}
    return d
  let i := words.idxOf "proc" + 4
  let i := if words[i-2]? == some "region" then i+1 else i
  unless words[i]? == some "via" do return d
  let target ← resolve words[i+1]!
  return {d with header := {d.header with content := .text (words.set (i+1) target)}}

/-- Assembly signatures begin at the entry clause. Indexing the frame
    lets physical schema references expand before the native leaf is typed. -/
def Declaration.parseAssembly (d : Declaration) : Except String Procedure := do
  let "asm" :: "proc" :: name :: words := d.words | d.header.problem "expected private asm proc NAME in ..."
  d.readSignature name false words

def Declaration.parseProcedure (d : Declaration) : Except String Procedure := do
  match d.words with
  | "foreign" :: _ => return (← d.foreignBinding).procedure
  | "proc" :: name :: raw | "method" :: name :: raw | "asm" :: "proc" :: name :: raw =>
    let cold := raw.head? == some "cold"
    let signature := if cold then raw.drop 1 else raw
    let signature := if signature.head? == some "deadlock_free" then signature.drop 1 else signature
    d.readSignature name cold signature
  | _ => d.header.problem "expected a procedure declaration"

def Declaration.procedure? (d : Declaration) : Except String (Option Procedure) := do
  if let some p := d.procedure then return some p
  if d.words.head?.any (["proc","foreign","method","asm"].contains ·) then
    return some (← d.parseProcedure)
  return none

/-- Procedure modifiers precede the proc keyword. Renaming a foreign
    procedure changes its Vive name and preserves its native target. -/
def Declaration.renameProcedure (d : Declaration) (name : String) : Declaration :=
  let kind := if d.words.head? == some "method" then "method" else "proc"
  let words := d.header.words.set (d.header.words.idxOf kind + 1) name
  {d with header := {d.header with content := .text words}, procedure := d.procedure.map fun p => {p with name}}

def Declaration.frameWords (d : Declaration) : List String :=
  match d.header.words.drop (d.header.words.idxOf "proc" + 2) with
  | "region" :: _ :: _ :: frame => (ForeignBinding.readCallback frame).2
  | "c" :: _ :: frame | "vtable" :: _ :: frame =>
    let (_,frame) := ForeignBinding.readCallback frame
    let (_,frame) := ForeignBinding.readEffect frame
    (ForeignBinding.readABI frame).2
  | frame => frame

/-- Reconstruct the physical contract for a generated logical worker. The
    structured signature keeps logical modes and ordered results as well. -/
def Declaration.worker (site : Line) (name : String) (sig : Signature) (body : Array Line) : Declaration :=
  let clause := fun (xs : List String) => if xs.isEmpty then ["-"] else xs
  let inputs := sig.entry.flatMap fun
    | .slot f => (if f.byValue then ["val"] else []) ++
      [f.name ++ (if f.live then "" else "?") ++ (f.type.map (":" ++ ·)).getD ""]
    | f => [f.entryToken]
  let exit := fun (e : Exit) => clause ((if e.inheritEntry then ["="] else []) ++ e.fields)
  let words := ["private","proc",name,"in"] ++ clause inputs ++ ["ok"] ++ exit sig.ok ++ ["err"] ++ exit sig.err
  {header := {site with content := .text words}, body, procedure := some ⟨name,sig,false⟩}

end Vive.Source
