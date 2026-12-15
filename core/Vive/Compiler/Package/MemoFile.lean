-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Memo
import Vive.JsonInput
import Vive.Source.Rows

/-! Two lines per checked frame. Admission decodes the frame and
    source metadata from the first and compares the second directly
    against the current input key. -/
namespace Vive.Compiler.Package
open Lean Core

deriving instance ToJson for MemberReads
deriving instance ToJson for AdmissionReport

namespace MemoFile

abbrev Header := String × SavedFrame × Option Json
abbrev Entry := String × Previous
abbrev Encoded := Std.HashMap String (String × Option Json)

structure Contents where
  previous : Array Entry := #[]
  encoded : Encoded := {}

def decode (line : String) : Result Header := JsonInput.parse line >>= fromJson?

def Contents.push (acc : Contents) (r : Header) (line key : String) : Contents :=
  let (name,frame,details) := r
  let ⟨previous,encoded⟩ := acc
  ⟨previous.push (name,⟨frame,.stored key⟩),encoded.insert name (line,details)⟩

def readFrom (lines : Array String) (i : Nat) (contents : Contents) : Result Contents := do
  if h : i < lines.size then
    let line := lines[i]
    let header ← decode line
    let some key := lines[i+1]? | throw s!"missing admission key for {header.1}"
    readFrom lines (i+2) (contents.push header line key)
  else return contents
termination_by lines.size - i

def read (lines : Array String) := readFrom lines 0 {}

/-- Read long keys in bulk and keep the line boundaries of `IO.FS.lines`. -/
def splitLines (text : String) : Array String :=
  Source.Rows.collectWith text (fun row =>
    let s := row.slice.toString
    some (if row.slice.stopPos.byteIdx < text.utf8ByteSize && s.back == '\r' then
      s.dropRight 1 else s)) {} #[]

/-- End each batch at a newline so code points and CR/LF pairs stay intact. -/
def readChunks (next : IO ByteArray) : IO (Array String) := do
  let append := fun (rows : Array String) bytes => do
    let some text := String.fromUTF8? bytes | throw (IO.userError "invalid UTF-8 in admission memo")
    return rows ++ splitLines text
  let mut pending := ByteArray.empty
  let mut rows := #[]
  repeat
    let chunk ← next
    if chunk.isEmpty then break
    match chunk.findIdx? (· == '\n'.toNat.toUInt8) with
    | none => pending := pending ++ chunk
    | some i =>
      rows ← append rows (chunk.copySlice 0 pending pending.size (i+1))
      pending := chunk.extract (i+1) chunk.size
  append rows pending

def readLines (path : System.FilePath) : IO (Array String) :=
  IO.FS.withFile path .read fun h => readChunks (h.read (1024*1024))

def load (file : Option String) : IO Contents := do
  let some path := file | return {}
  IO.ofExcept (read (← readLines path))

inductive Packet where
  | retained (line : String) (omitBody : Bool)
  | fresh (header : Header)

def Packet.text : Packet → String
  | .retained line _ => line
  | .fresh header => JsonOutput.document (toJson header)

def Packet.omitBody : Packet → Bool
  | .retained _ omitBody => omitBody
  | .fresh _ => false

def packet (hits : Std.HashSet String) (encoded : Encoded) (incremental : Bool)
    (name : String) (prev : Previous) (m : Member) : Packet :=
  let details := if incremental then m.body.bind Body.details? else none
  let old := if hits.contains name then encoded[name]? else none
  match old.filter (·.2 == details) with
  | some (line,_) => .retained line details.isSome
  | none => .fresh (name,prev.toSavedFrame,details)

def writeRows (h : IO.FS.Handle) (hits : Std.HashSet String) (encoded : Encoded) (incremental : Bool)
    (entries : List Entry) (input : List Member) (members : Array Member) (cached : Array String) :
    IO (Array Member × Array String) := do
  let (name,prev)::es := entries | return (members,cached)
  let m::ms := input | return (members,cached)
  let row := packet hits encoded incremental name prev m
  h.putStrLn row.text
  h.putStrLn prev.key.encode
  if row.omitBody then
    writeRows h hits encoded incremental es ms (members.push {m with body := none}) (cached.push name)
  else
    writeRows h hits encoded incremental es ms (members.push m) cached

def response (report : AdmissionReport) (incremental : Bool) (members : List Member) (cached : Array String) : Json :=
  let data := toJson {report with image := {report.image with members}}
  if incremental then data.setObjVal! "cachedBodies" (toJson cached) else data

/-- The persistent driver already holds the body from each matching row.
    Ordinary admission always returns a self-contained image. -/
def publish (output : String) (result : Product) (encoded : Encoded) (incremental : Bool) : IO Json := do
  IO.FS.withFile (output ++ ".memo") .write fun h => do
    let (members,cached) ← writeRows h (.ofList result.reused) encoded incremental result.cache result.image.members #[] #[]
    return response result.toAdmissionReport incremental members.toList cached

end MemoFile
end Vive.Compiler.Package
