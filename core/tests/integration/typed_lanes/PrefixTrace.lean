-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Run
import Lean.Data.Json

open Vive Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine Lean

private def trace (p : Checked) (proc : CheckedProc) (source : Array UInt8) (size : Nat)
    (reject : UInt64) : Result Json := do
  unless source.size ≤ 33 && size ≤ 264 do throw "prefix trace fixture exceeds its bound"
  let some (_,cursor) := (proc.decl.args ++ proc.decl.locals).zipIdx.find? (·.1.name == "i")
    | throw "missing checked scatter cursor"
  let base := p.byteData.size
  let views := p.byteData.map ByteArray.mk ++ #[ByteArray.mk source, ByteArray.mk (Array.replicate size 173)]
  let mut state := frame proc #[some (.byteView ⟨base,0,source.size⟩),
    some (.byteView ⟨base+1,0,size⟩), some (.word source.size.toUInt64), some (.word reject)]
  let mut stack := []
  let mut mem : Memory := {regions := views}
  let mut writes : Array (Nat × Array Nat) := #[]
  let mut committed := 0
  for _ in [:1024] do
    let op := state.proc.code[state.pc]!
    match ← advance p {} state stack mem with
    | .stop (.returned ok _) final =>
      unless final.regions[base]!.data == source do throw "source bytes changed"
      unless final.regions[base+1]!.data == mem.regions[base+1]!.data do
        throw "unrecorded terminal destination change"
      return Json.mkObj [("ok", toJson ok), ("completedRows", toJson committed),
        ("writes", toJson writes), ("destination", toJson (final.regions[base+1]!.data.map UInt8.toNat))]
    | .stop (.fault message) _ => throw message
    | .next next rest updated =>
      let before := mem.regions[base+1]!.data
      let after := updated.regions[base+1]!.data
      match op with
      | .step (.byteStore dst index _ layout) yes no =>
        unless yes != no && next.proc.decl.name == state.proc.decl.name do throw "unobservable store edge"
        if next.pc == yes then
          let view ← readByteView state.slots dst
          let offset := view.start + (← readInteger state.slots index).toNat
          let stop := offset + layout.bytes
          unless view.region == base+1 && writes.size < 66 && stop ≤ size &&
              before.extract 0 offset == after.extract 0 offset &&
              before.extract stop size == after.extract stop size do
            throw "store left bounded destination trace"
          writes := writes.push (offset, (after.extract offset stop).map UInt8.toNat)
        else unless before == after do throw "refused store changed destination"
      | .ret ok =>
        let [continuation] := stack | throw "unexpected helper return stack"
        let caller := continuation.caller
        let .step (.call callee _ _ _) yes no := caller.proc.code[caller.pc]!
          | throw "helper return did not come from a checked call"
        unless caller.proc.decl.name == proc.decl.name && next.proc.decl.name == proc.decl.name &&
            callee == state.proc.decl.name && rest.isEmpty && next.pc == (if ok then yes else no) &&
            (← readInteger caller.slots (.reg cursor)).toNat == committed && before == after do
          throw "unexpected scatter row transition"
        if ok then committed := committed + 1
      | _ => unless before == after do throw "unrecorded Reference destination change"
      state := next
      stack := rest
      mem := updated
  throw "prefix trace exhausted its step budget"

private structure Inputs where
  source : Array Nat
  size : Nat
  reject : Nat
  deriving FromJson
def main (args : List String) : IO Unit := do
  let [source] := args | throw (IO.userError "expected typed-lane fixture")
  let program ← Compiler.load source
  let p := (← IO.ofExcept (lowerKeys program "scatter")).declineAssembly
  let proc ← IO.ofExcept (findProc p "scatter")
  IO.ofExcept (Capabilities.checkCallable p)
  let input ← (← IO.getStdin).getLine
  let rows : Array Inputs ← IO.ofExcept (Json.parse input >>= fromJson?)
  for ⟨bytes,size,reject⟩ in rows do
    unless bytes.all (· ≤ 255) && reject ≤ 255 do throw (IO.userError "fixture word exceeds byte range")
    IO.println (← IO.ofExcept (trace p proc (bytes.map Nat.toUInt8) size reject.toUInt64)).compress
