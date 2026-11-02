import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def filled (n : Nat) : ByteArray := ⟨Array.replicate n (0xa5 : UInt8)⟩

private def invoke (p : Checked) (name : String) (args : List HostInput)
    (output : Option UInt64) : IO (Array ByteArray) := do
  let (r, views) ← IO.ofExcept <| runHostObserved p name args 100000
    { maxElements := 0, denyAttempt := some 0 }
  unless r.ok == output.isSome && r.word == output && r.fault.isNone &&
      r.allocationsAttempted == 0 && r.ownersReleased.isEmpty && r.elementsHeld == 0 do
    throw <| IO.userError s!"{name}: unexpected execution {repr r}"
  return views

def main : IO Unit := do
  let p ← Vive.Compiler.load "std/md5.vive"
  let msg := (String.join (List.replicate 8 "1234567890")).toUTF8
  let want : Array UInt8 := #[0x57,0xed,0xf4,0xa2,0x2b,0xe3,0xc9,0x55,
                              0xac,0x49,0xda,0x2e,0x21,0x07,0xb6,0x7a]
  for chunks in [[msg], [msg.extract 0 55, ByteArray.empty, msg.extract 55 msg.size]] do
    let state ← invoke p "md5_init" [.mutbytes (filled 88)] (some 88)
    let mut ctx := state[0]!
    for chunk in chunks do
      let next ← invoke p "md5_update" [.mutbytes ctx, .bytes chunk] (some chunk.size.toUInt64)
      unless next[1]!.data == chunk.data do throw (IO.userError "changed input")
      ctx := next[0]!
    let refused ← invoke p "md5_final" [.mutbytes ctx, .mutbytes (filled 15)] none
    unless refused[0]!.data == ctx.data && refused[1]!.data == (filled 15).data do
      throw (IO.userError "short output changed the context or destination")
    let done ← invoke p "md5_final" [.mutbytes ctx, .mutbytes (filled 16)] (some 16)
    unless done[1]!.data == want do throw (IO.userError "wrong RFC 1321 digest")
  IO.println "MD5 reference: full and split RFC message, refusal, and zero attempted allocations passed."
