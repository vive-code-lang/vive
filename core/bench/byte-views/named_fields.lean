import Vive.Core.Check
import Vive.Core.Reference.Host
import Vive.Compiler.Load

open Vive.Core

private def program (named : Bool) : IO Checked := do
  let first := if named then "Packet.first" else "1 u16be"
  let last := if named then "Packet.last" else "4 u24le"
  let header := if named then "bytefields Packet 7 first:u16be@1 last:u24le@4\n" else ""
  let source := "import storage\n" ++ header ++
    "proc update in view:mutbytes a:word b:word ok = err =\n" ++
    s!"  bytes.write view {first} a ?\nnext: bytes.write view {last} b ?\n  return ok\nend\n"
  IO.ofExcept (Vive.Compiler.fromFiles {texts := [("fixture.vive", source)]})

private def observe (entry : HostEntry) (input : ByteArray) (fuel : Nat) : String :=
  match entry.runObserved [.mutbytes input, .word 0x1234, .word 0x56789a] fuel with
  | .error s => s
  | .ok (result, regions) => reprStr (result, regions.map ByteArray.data)

def main : IO Unit := do
  let direct ← program false
  let named ← program true
  let a ← IO.ofExcept <| prepareHostEntry direct "update"
  let b ← IO.ofExcept <| prepareHostEntry named "update"
  let some raw := direct.findProc? "update" | throw <| IO.userError "missing literal update"
  let some resolved := named.findProc? "update" | throw <| IO.userError "missing named update"
  unless reprStr raw.code == reprStr resolved.code && raw.unwind == resolved.unwind do
    throw <| IO.userError "named accesses changed the checked instructions or unwind states"
  for len in [:10] do
    let input := ByteArray.mk (Array.replicate len (0xaa : UInt8))
    for fuel in [:8] do
      unless observe a input fuel == observe b input fuel do
        throw <| IO.userError s!"named access changed the result at length {len}, fuel {fuel}"
  let (short, buffers) ← IO.ofExcept <| b.runObserved [.mutbytes ⟨#[0xaa,0xaa,0xaa]⟩, .word 0x1234, .word 1]
  unless !short.ok && buffers[0]!.data == #[0xaa, 0x12, 0x34] do
    throw <| IO.userError "a later short-field refusal lost an earlier write"
