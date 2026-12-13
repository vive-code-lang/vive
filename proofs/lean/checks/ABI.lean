-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import ViveProofs.ABI.Tuple.Profiles
import ViveProofs.ABI.Tuple.Services.Closed
import ViveProofs.Exports.Axis

/-! Exercise both C result conventions and both optimization profiles. -/
open ViveProofs.ABI
namespace ViveChecks.ABI

private def pair := "pub proc pair in seed:word limit:word first?:word second?:word ok = first second err =
  locals i:word total:word sample:word
  set i seed
  set total 1
loop:
  lt i limit else done
  mul sample i 7
  eq sample 42 -> refused again
again:
  xor total total sample
  add i i 8
  jump loop
done:
  set first i
  set second total
  return ok
refused: return err
end"

run_cmd
  let files : Vive.Source.Files := {texts := [("pair.vive",pair)]}
  let t ← IO.ofExcept (ViveProofs.Surface.certify files "pair")
  for style in [false,true] do
    let req : ViveProofs.Exports.Request := {symbol := "vive_pair",options := {valueRoots := if style then ["vive_pair"] else []}}
    let c ← IO.ofExcept (Vive.Compiler.ValueABI.Rendered.readBoth (.framed 2 2) t.input t.selected.graph "pair" req)
    let dst : Vive.C.Scalar.Destinations := fun i => 16 + i.toUInt64 * 8
    let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 (some 99) true)
    let maxWord : UInt64 := 18446744073709551615
    for fast in [true,false] do
      let macros := fun key => fast && key == "__OPTIMIZE__"
      for (seed,limit,expected) in [(maxWord-1,maxWord,none),(0,17,some [24,73]),(6,6,some [6,1])] do
        let args := Vive.Compiler.ValueABI.words [seed,limit]
        let .returned ok fields store := Tuple.Profiles.call c macros args dst caller 100 | throwError "missing tuple return"
        let stored := [0,1].map fun i => (store (dst i).toNat).bind (·.contents)
        let result := if style then some (expected.getD [0,0]) else none
        let writes := if style then [99,99] else expected.getD [99,99]
        unless ok == expected.isSome && fields == result && stored == writes.map some do
          throwError "incorrect publication in a profiled tuple"


run_cmd do
  let files ← Vive.Source.load "../../core/std/strided_range.vive"
  let symbol := "vive_rows"
  for valueRoots in [[],[symbol]] do
    discard <| IO.ofExcept (ViveProofs.Exports.Axis.certify files "byte_rows_envelope"
      {symbol, options := {valueRoots}})

  -- Replay the signed endpoint checks and the count through the emitted pointer wrapper.
  let name := "affine_slot_count"
  let source ← IO.ofExcept (ViveProofs.Surface.certify files name)
  let code ← IO.ofExcept (Vive.Compiler.ValueABI.Rendered.readBoth (.framed 4 1)
    source.input source.selected.graph name {symbol := "vive_slots"})
  let hi : UInt64 := -1
  let cases_ : List (UInt64 × UInt64 × UInt64 × UInt64) := [
    (hi,0,hi,0), (0,1,0,0), (1,7,3,7), (19,7,-3,7), (hi,hi,0,1),
    (0,hi,1,1), (0,4,hi/3,1), (hi,2,0x8000000000000000,4), (0,3,-1,1), (hi,2,1,4), (0,hi,3,1)]
  let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 (some 99) true)
  for (origin,count,stride,width) in cases_ do
    let a := ViveProofs.Arithmetic.Axis.ofWords 1 count stride
    let first := origin.toNat - a.first
    let last := first + a.travel
    let valid := count == 0 || (width != 0 && a.first ≤ origin.toNat && last < 2^64)
    let result := ViveProofs.Arithmetic.Axis.slotCount count.toNat (first/width.toNat) (last/width.toNat)
    let args := Vive.Compiler.ValueABI.words [origin,count,stride,width]
    let .returned ok _ store := Tuple.Profiles.call code (fun _ => false) args (fun _ => 16) caller 100
      | throwError "missing slot count"
    unless ok == valid && (store 16).bind (·.contents) == some (if valid then result else 99) do
      throwError "incorrect count or refusal at {origin}, {count}, {stride}, {width}"

-- Narrow arithmetic and a converted branch can occur in the same tuple worker.
run_cmd
  let text := "pub fn pair(a b:word) -> sum flag:word
  low := (a +% b) & 0xffffffff
  valid := if 0 < b && b <= 1024 then 1 else 0
  return low, valid"
  let p ← IO.ofExcept (Vive.Compiler.fromSource text)
  let req : ViveProofs.Exports.Request := {symbol := "vive_pair"}
  discard <| IO.ofExcept (Vive.Compiler.ValueABI.Rendered.readExport (.framed 2 2) p p "pair" req)

private def supplied := "extern c proc obtain = vv_obtain in x:word a?:word b?:word ok = a b err =
pub proc pair in x:word a?:word b?:word ok = a b err =
  call obtain x a b ?
  return ok
end
pub proc check_pair in x:word ok = err =
  locals a:word b:word
  call pair x a b ?
  return ok
end"

open Vive.C.Scalar.Foreign in
run_cmd
  let files : Vive.Source.Files := {texts := [("supplied.vive",supplied)]}
  for (root,width) in [("pair",2),("check_pair",0)] do
    let t ← IO.ofExcept (ViveProofs.Surface.certify files root)
    let r : Vive.Compiler.Rendered.Request := {symbol := "vive_pair"}
    let candidate ← IO.ofExcept (Vive.Compiler.Rendered.Authority.inspect r t.input t.selected.graph root)
    let action := (r.withGrants candidate.names).emit t.input root
    let l := (← IO.ofExcept (r.prepare t.selected.graph root)).lowering
    let _ ← IO.ofExcept (Vive.Compiler.ValueABI.Rendered.Services.profiled t.selected.graph l.graph root 1 width false action)
    let dst : Vive.C.Scalar.Destinations := fun i => 16 + 8*i.toUInt64
    let caller := fun _ => some (Vive.C.Scalar.Cell.mk .u64 (some 347) true)
    for take in [true,false] do
      let svc : Service (List Words) := fun _ args calls => (⟨take,#[none,some 31,some 40]⟩,args::calls)
      let (.returned ok none out,seen) := Tuple.Services.selected action (fun _ => false) svc [3] dst caller [] 100
        | throwError "expected provider return"
      let values := [0,1].map fun i => (out (dst i).toNat).bind (·.contents)
      unless seen == [#[some 3,none,none]] && ok == take &&
          values == (if take && width > 0 then [some 31,some 40] else [some 347,some 347]) do
        throwError "lost a provider effect or published the wrong tuple"

end ViveChecks.ABI
