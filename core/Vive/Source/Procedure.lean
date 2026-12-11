-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature
import Vive.Source.Signature.Render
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

def readScope (threadSafe : Bool) : List String → Core.ForeignMode × List String
  | "noescape" :: "ambient" :: ws => (.noescape threadSafe true, ws)
  | "noescape" :: "saved_fp" :: ws => (.savedFP threadSafe, ws)
  | "noescape" :: "default_fp" :: ws => (.defaultFP threadSafe, ws)
  | "noescape" :: ws => (.noescape threadSafe, ws)
  | ws => (if threadSafe then .threadSafe else .localCall, ws)

def readMode (d : Declaration) : Except String (Core.ForeignMode × List String) :=
  match d.words with
  | "foreign" :: "trusted" :: "nounwind" :: ws => pure (readScope false ws)
  | "foreign" :: "trusted" :: "threadsafe" :: "nounwind" :: ws => pure (readScope true ws)
  | "foreign" :: "trusted" :: "transfer" :: "nounwind" :: ws => pure (.transport, ws)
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
    return ⟨← read frame,.region (.ofFields first extent),mode,callback,none,none⟩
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

private def nameIndex (d : Declaration) :=
  let keyword := if d.words.head? == some "method" then "method" else "proc"
  d.header.words.idxOf keyword + 1

/-- Procedure modifiers precede the proc keyword. Renaming a foreign
    procedure changes its Vive name and preserves its native target. -/
def Declaration.renameProcedure (d : Declaration) (name : String) : Declaration :=
  let words := d.header.words.set (nameIndex d) name
  {d with header := {d.header with content := .text words}, procedure := d.procedure.map fun p => {p with name}}

private def frameParts (d : Declaration) : List String × List String :=
  let raw := match d.header.words.drop (nameIndex d + 1) with
    | "region" :: _ :: _ :: frame => (ForeignBinding.readCallback frame).2
    | "c" :: _ :: frame | "vtable" :: _ :: frame =>
      let (_,frame) := ForeignBinding.readCallback frame
      let (_,frame) := ForeignBinding.readEffect frame
      (ForeignBinding.readABI frame).2
    | frame => frame
  raw.span (fun w => w == "cold" || w == "deadlock_free")

/-- Canonical physical spelling for API fingerprints and forwarding workers. -/
def Declaration.frameWords (d : Declaration) : List String :=
  let (flags,entry) := frameParts d
  flags ++ if entry.head? == some "(" then d.procedure.get!.frame.render (physical := true) else entry

/-- Print the checked frame, keeping procedure modifiers and native bindings. -/
def Declaration.writeFrame (d : Declaration) (frame : Signature) : Declaration :=
  let words := d.header.words
  let pre := words.take (words.length - (frameParts d).2.length)
  { d with header := {d.header with content := .text (pre ++ frame.render (physical := true))}
           procedure := d.procedure.map fun p => {p with frame} }

/-- Reconstruct the physical contract for a generated logical worker. The
    structured signature keeps logical modes and ordered results as well. -/
def Declaration.worker (site : Line) (name : String) (sig : Signature) (body : Array Line) : Declaration :=
  let words := ["private","proc",name] ++ sig.render
  {header := {site with content := .text words}, body, procedure := some ⟨name,sig,false⟩}

end Vive.Source
