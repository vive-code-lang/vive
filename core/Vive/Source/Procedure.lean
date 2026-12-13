-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature
import Vive.Source.Signature.Render
import Vive.Source.Signature.Labels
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

def readMode : List String → Core.ForeignMode × List String
  | "threadsafe" :: ws => readScope true ws
  | "transfer" :: ws => (.transport, ws)
  | ws => readScope false ws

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
  let "extern" :: kind :: raw := d.words | d.header.problem "expected an extern binding"
  let (mode, words) := if kind == "region" then (.noescape, raw) else ForeignBinding.readMode raw
  let "proc" :: name :: "=" :: first :: sig := words |
    d.header.problem "expected a provider mode and proc NAME = TARGET followed by a frame signature"
  -- A C binding uses the visible input paths. Keep the caller's
  -- role signature intact and name the native slots at this boundary.
  let read := fun sig => match d.procedure with
    | some p =>
      if kind != "c" || (p.frame.logical.bind (·.inputPaths?)).isNone then pure p
      else
        let names := inputLabels p.frame.logical
        pure {p with frame := p.frame.relabel fun n => names.getD n n}
    | none => d.readSignature name false sig
  if kind == "region" then
    let extent :: body := sig | d.header.problem "expected region ADDRESS EXTENT"
    let (callback,frame) := ForeignBinding.readCallback body
    return ⟨← read frame,.region (.ofFields first extent),mode,callback,none,none⟩
  let target ← ForeignBinding.readTarget d.header kind first
  let (callback,sig) := ForeignBinding.readCallback sig
  let (effect,sig) := ForeignBinding.readEffect sig
  let (abi,sig) := ForeignBinding.readABI sig
  return ⟨← read sig,target,mode,callback,effect,abi⟩

/-- Mapper and callback targets belong to the declaring file's lexical scope. -/
def Declaration.mapCallback [Monad m] (d : Declaration) (resolve : String → m String) : m Declaration := do
  let words := d.header.words
  let i ← if d.words.head? == some "map" then
      pure (words.idxOf "map" + 4 + (d.words[2]? == some "reverse").toNat)
    else do
      let via := if d.words.head? == some "extern" then
          words.idxOf "proc" + 4 + (d.words[1]? == some "region").toNat
        else words.idxOf "dispose" + 1
      unless words[via]? == some "via" do return d
      pure (via+1)
  let some name := words[i]? | return d
  let target ← resolve name
  return {d with header := {d.header with content := .text (words.set i target)}}

/-- Assembly signatures begin at the entry clause. Indexing the frame
    lets physical schema references expand before the native leaf is typed. -/
def Declaration.parseAssembly (d : Declaration) : Except String Procedure := do
  let "asm" :: "proc" :: name :: words := d.words | d.header.problem "expected asm proc NAME in ..."
  d.readSignature name false words

def Declaration.parseProcedure (d : Declaration) : Except String Procedure := do
  match d.words with
  | "extern" :: _ => return (← d.foreignBinding).procedure
  | "proc" :: name :: raw | "method" :: name :: raw | "asm" :: "proc" :: name :: raw =>
    let cold := raw.head? == some "cold"
    let signature := if cold then raw.drop 1 else raw
    let signature := if signature.head? == some "deadlock_free" then signature.drop 1 else signature
    d.readSignature name cold signature
  | _ => d.header.problem "expected a procedure declaration"

def Declaration.procedure? (d : Declaration) : Except String (Option Procedure) := do
  if let some p := d.procedure then return some p
  if d.words.head?.any (["proc","extern","method","asm"].contains ·) then
    return some (← d.parseProcedure)
  return none

private def nameIndex (d : Declaration) :=
  let keyword := match d.words with
    | "method" :: _ => "method"
    | "map" :: _ => "map"
    | _ => "proc"
  d.header.words.idxOf keyword + 1

/-- Procedure modifiers precede the proc keyword. Renaming a foreign
    procedure changes its Vive name and preserves its native target. -/
def Declaration.renameProcedure (d : Declaration) (name : String) : Declaration :=
  let words := d.header.words.set (nameIndex d) name
  {d with header := {d.header with content := .text words}, procedure := d.procedure.map fun p => {p with name}}

private def frameParts (d : Declaration) : List String × List String :=
  let tail := d.header.words.drop (nameIndex d + 1)
  let raw := match d.words with
    | "extern" :: "region" :: _ => (ForeignBinding.readCallback (tail.drop 3)).2
    | "extern" :: _ =>
      let (_,frame) := ForeignBinding.readCallback (tail.drop 2)
      let (_,frame) := ForeignBinding.readEffect frame
      (ForeignBinding.readABI frame).2
    | _ => tail
  raw.span (fun w => w == "cold" || w == "deadlock_free")

/-- Canonical physical spelling for API fingerprints and forwarding workers. -/
def Declaration.frameWords (d : Declaration) (projected : Option Signature := none) : List String :=
  let (flags,entry) := frameParts d
  let frame := projected <|> if entry.head? == some "(" || d.words.head? == some "map"
    then some d.procedure.get!.frame else none
  flags ++ frame.elim entry (·.render (physical := true))

/-- Print the checked frame, keeping procedure modifiers and native bindings. -/
def Declaration.writeFrame (d : Declaration) (frame : Signature) : Declaration :=
  let words := d.header.words
  let pre := words.take (words.length - (frameParts d).2.length)
  { d with header := {d.header with content := .text (pre ++ frame.render (physical := true))}
           procedure := d.procedure.map fun p => {p with frame} }

/-- The implementation was checked with its local place names. Publish
    the declaration's labels on the resolved frame in the client header. -/
def Declaration.publicLabels (d : Declaration) : Declaration := Id.run do
  if d.sourceSlots.isEmpty then return d
  let some proc := d.procedure | return d
  let names := Std.HashMap.ofList d.sourceSlots
  return d.writeFrame (proc.frame.relabel fun n => names.getD n n)

/-- Reconstruct the physical contract for a generated logical worker. The
    structured signature keeps logical modes and ordered results as well. -/
def Declaration.worker (site : Line) (name : String) (sig : Signature) (body : Array Line) : Declaration :=
  let words := ["private","proc",name] ++ sig.render
  {header := {site with content := .text words}, body, procedure := some ⟨name,sig,false⟩}

end Vive.Source
