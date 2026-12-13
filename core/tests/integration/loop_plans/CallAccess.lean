import Vive.Core.Optimize.EffectSummary
import Vive.Compiler.Load
import Vive.Core.Optimize.Loops.AccessSummary
import Vive.Core.Optimize.Loops.Backing
import Vive.Core.Reference.Machine

open Vive.Core Vive.Core.Loops Vive.Core.Reference

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def value (x : UInt64) : Option Reference.Value := some (.word x)
private def view (n : Nat) : Option Reference.Value := some (.byteView ⟨0,0,n⟩)

private def run (g : Checked) (p : CheckedProc) (args : Slots) (data : Array UInt8) : IO (Bool × Array UInt8) := do
  let (stop,mem) ← IO.ofExcept (Machine.exec g {} 4096 (Machine.frame p args) [] {regions := #[⟨data⟩]})
  let .returned ok _ := stop | throw (IO.userError "call faulted")
  return (ok,mem.regions[0]!.data)

private def planar : IO Unit := do
  let g ← Vive.Compiler.load "tests/fixtures/media/planar_color.vive"
  let effects := EffectPlan.build g (InputPlan.analyze g)
  let write ← IO.ofExcept (g.procedure "sws_rgb_write")
  let pixel ← IO.ofExcept (g.procedure "sws_yuv_rgb")
  for kind in [0,1,2] do
    let args : Array AccessSummary.Input := (Array.replicate 11 {}).set! 0 {constant := some kind}
    let some colors := AccessSummary.project? effects "sws_yuv_rgb" args | throw (IO.userError "lost color call")
    let bound := colors.outputs[10]!.maximum
    check (bound == 0xffffff) "clipped RGB upper bound changed"
    for y in [0,16,255,0xffffffffffffffff] do
      let values := #[kind,y,77,193,76309,104597,132201,0-25675,0-53279,8192]
      let exact : Array AccessSummary.Input := values.map (fun n => {constant := some n}) ++ #[{}]
      let some issued := AccessSummary.project? effects "sws_yuv_rgb" exact | throw (IO.userError "lost scalar return")
      let (out,_) ← IO.ofExcept (Machine.exec g {} 4096 (Machine.frame pixel (values.map value ++ #[none])) [] {})
      let .returned true slots := out | throw (IO.userError "source color call refused")
      let result ← IO.ofExcept (readArg slots (.reg 10))
      check (result.toNat ≤ bound && issued.outputs[10]!.constant? == some result) "incorrect nested call result"
    for layout in [0,1,2,3,4,5] do
      let width := if layout ≤ 1 then 3 else 4
      let args := #[{}, {constant := some layout}, {}, {maximum := bound : AccessSummary.Input}]
      let some store := AccessSummary.project? effects "sws_rgb_write" args | throw (IO.userError "lost pixel store")
      check (store.accesses == #[⟨0,⟨some 2,0⟩,width,true⟩]) "incorrect pixel footprint"
      let mut bytes : Array UInt8 := if layout % 2 == 0 then #[18,171,254] else #[254,171,18]
      if width == 4 then bytes := bytes.push 255
      for n in [2 + width - 1,2 + width] do
        let before := Array.replicate (n+2) (0xa5 : UInt8)
        let (ok,after) ← run g write #[view n,value layout,value 2,value 0x12abfe] before
        let expected := if ok then (before.extract 0 2) ++ bytes ++ before.extract (2+width) before.size else before
        check (ok == (2+width ≤ n) && after == expected) "guarded pixel call changed an output byte"
  let some joined := AccessSummary.project? effects "sws_rgb_write" #[{},{},{},{maximum := 0xffffff}] |
    throw (IO.userError "lost the joined store")
  check ((joined.accesses.map (·.width)).toList.mergeSort == [3,4]) "unknown layout lost a possible field width"
  let fixed := fun n => AccessSummary.project? effects "sws_rgb_write"
    #[{window := some (2,n)}, {constant := some 2}, {constant := some 0}, {maximum := 0xffffff}]
  let some narrowed := fixed 4 | throw (IO.userError "lost a fitted subwindow")
  check (narrowed.accesses == #[⟨0,⟨none,2⟩,4,false⟩,⟨0,⟨none,2⟩,4,true⟩] && (fixed 3).isNone)
    "a callee subwindow must fit its caller and its own field"

private def mjpeg : IO Unit := do
  let g ← Vive.Compiler.load "tests/fixtures/media/idct.vive"
  let effects := EffectPlan.build g (InputPlan.analyze g)
  let p ← IO.ofExcept (g.procedure "jpeg_basis")
  let some bounded := AccessSummary.project? effects "jpeg_basis" #[{maximum := 63}] |
    throw (IO.userError "lost the bounded IDCT table")
  check (bounded.outputs[0]!.maximum == 65535 &&
    (AccessSummary.project? effects "jpeg_basis" #[{maximum := 64}]).isNone) "incorrect lookup extent or element width"
  for precision in [8,12] do
    let some pixel := AccessSummary.project? effects "jpeg_pixel" #[{},{constant := some precision}] |
      throw (IO.userError "lost the MJPEG clip")
    check (pixel.outputs[0]!.maximum == 2^precision.toNat - 1) "lost a bound across the clip's control-flow join"
  for i in [0,17,63] do
    let some summary := AccessSummary.project? effects "jpeg_basis" #[{constant := some i}] |
      throw (IO.userError "lost a fitted table lookup")
    let (out,_) ← IO.ofExcept (Machine.exec g {} 8 (Machine.frame p #[value i]) [] {})
    let .returned true slots := out | throw (IO.userError "original table refused")
    let result ← IO.ofExcept (readArg slots (.reg 0))
    check (summary.outputs[0]!.constant? == some result) "lost the original basis value"

private def negative : IO Unit := do
  let g ← IO.ofExcept (Vive.Compiler.fromSource "pub proc guarded in dst:mutbytes x:word mode:word ok = err =
  bytes.store dst 1 x ?
  eq mode 0 ?
  return ok
end
pub proc increment in dst:mutbytes x:word ok = err =
  add x x 1
  bytes.store dst 0 x ?
  return ok
end
pub proc copy_pixel in src:bytes dst:mutbytes off:word ok = err =
  locals pixel:word
  bytes.load pixel src off ?
  bytes.store dst off pixel ?
  return ok
end")
  let foreignDecl := {(default : Proc) with name := "opaque", nativeLeaf := some (.external "opaque")}
  let branch := {(default : Proc) with name := "conditional_loop", args := [{name := "mode",ty := .word,live := true}]}
  let cycle := CheckedProc.ofCode branch #[.step (.cmp .eq (.reg 0) (.lit 0)) 1 2,.ret true,.jump 2]
  let g := {g with procs := cycle :: CheckedProc.ofCode foreignDecl #[.ret true] :: g.procs}
  let effects := EffectPlan.build g (InputPlan.analyze g)
  check (AccessSummary.project? effects "opaque" #[]).isNone "trusted foreign code acquired a checked footprint"
  check ((AccessSummary.project? effects "conditional_loop" #[{}]).isNone &&
    (AccessSummary.project? effects "conditional_loop" #[{constant := some 0}]).isSome)
    "a reachable backedge must remain in the source, and an unselected backedge may be omitted"
  check (AccessSummary.project? effects "guarded" #[{},{maximum := 255},{}]).isNone "lost refusal after a published write"
  let p ← IO.ofExcept (g.procedure "guarded")
  let (ok,bytes) ← run g p #[view 2,value 73,value 1] #[11,22]
  check (!ok && bytes == #[11,73]) "original callee failed to publish the refusal prefix"
  check (AccessSummary.project? effects "increment" #[{},{maximum := 255}]).isNone "255 + 1 can refuse an octet store"
  check (AccessSummary.project? effects "increment" #[{},{maximum := 254}]).isSome "fitted increment was rejected"
  let copy ← IO.ofExcept (g.procedure "copy_pixel")
  let some memory := AccessSummary.project? effects "copy_pixel" #[{},{},{}] | throw (IO.userError "lost copy")
  check (memory.accesses == #[⟨0,⟨some 2,0⟩,1,false⟩,⟨1,⟨some 2,0⟩,1,true⟩]) "copy footprint lost its source"
  let backing := effects.backings copy.slotTable #[0,1]
  check (backing.separationAt 0 false 0 1 == .guard 0 1) "overlapping host arguments need a guard"

private def siblingReturns : IO Unit := do
  let graph ← IO.ofExcept (Vive.Compiler.fromSource r#"
fn reversed(edit hi lo:mutbytes) -> low:mutbytes@lo, high:mutbytes@hi
  using on fail high = edit hi[..]
  low = edit lo[..]
pub fn parts(cut:word,edit src:mutbytes) -> start finish:mutbytes
  if cut > src.len fail
  rest := src.len - cut
  return reversed(edit src[cut,rest], edit src[0,cut])?
fn read(a b:bytes) -> one:bytes@a, two:bytes@b
  using on fail one = a[..]
  two = b[..]
pub fn maybe(src:bytes, cut overlap:word) -> first last:bytes
  if overlap != 0
    return read(src[0,cut], src[0,cut])?
  return read(src[0,cut], src[cut,cut])?
pub fn redraw(edit data:mutbytes, n:word)
  for round in ..2
    width := n + round
    a tail := parts(width, edit data)?
    b rest := parts(width, edit tail)?
    for i in ..width
      a[i] = 17 +% round
      b[i] = 34 +% round
pub fn rebound(src:bytes, n overlap:word) -> left right:bytes
  left right = read(src[0,n], src[n,n])?
  if overlap != 0
    drop right
    using on fail left
    right = src[0,n]
"#)
  let effects := EffectPlan.build graph (InputPlan.analyze graph)
  let some pair := (effects.summary "parts").split? | throw (IO.userError "missed reversed sibling loans")
  check (pair.actual? [0,4,2,1] [⟨1,.lit 2,.lit 5,1⟩] == some ⟨4,2,1⟩) "lost the narrowed parent"
  check ((pair.actual? [0,4,2,1,2] []).isNone) "ignored a later writeback"
  check ((effects.summary "maybe").split?.isNone) "ignored a path with overlapping inputs"
  check ((effects.summary "rebound").split?.isNone) "kept a split after rebinding a child to its sibling"
  let draw ← IO.ofExcept (graph.procedure "redraw")
  for (success, expected) in [(true, #[18,18,18,35,35,35,0]), (false, #[17,17,34,34,0])] do
    let n := expected.size
    let (ok,after) ← run graph draw #[view n,value 2] (Array.replicate n 0)
    check (ok == success && after == expected) "changed writes on a repeated split"

def LoopPlanCases.calls : IO Unit := do
  siblingReturns
  planar
  mjpeg
  negative
  IO.println "Checked 18 planar call summaries, fitted/truncated pixel writes, MJPEG table lookups and fallbacks."
