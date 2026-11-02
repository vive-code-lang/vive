import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main : IO Unit := do
  let p ← Vive.Compiler.load "bench/host-results/results.vive"
  let frame := fun rate => runHostObserved p "frame_shape"
    [.bytes ⟨#[7]⟩, .mutbytes ⟨#[9]⟩, .word 2, .word rate, .word 16, .word 512]
  let (ok, views) ← IO.ofExcept (frame 48000)
  unless ok.ok && ok.outputs == [("pcm",0x100000001), ("consumed",0x200000202)] &&
      views.map ByteArray.data == #[#[7],#[2]] do
    throw (IO.userError s!"incorrect frame results: {repr ok}")
  for rate in [0,1] do
    let (r, views) ← IO.ofExcept (frame rate)
    unless !r.ok && r.outputs.isEmpty && r.word.isNone && r.fault.isSome == (rate == 1) &&
        views.map ByteArray.data == #[#[7],#[2]] do
      throw (IO.userError s!"incorrect failure publication: {repr r}")
  let (three, _) ← IO.ofExcept (runHostObserved p "three" [.word 7])
  unless three.outputs == [("a",7), ("b",8), ("c",9)] do throw (IO.userError "wrong result order")
  for (bytes, success, expected) in [(#[3,4], true, #[3,4]), (#[3], false, #[3,8])] do
    let (r, views) ← IO.ofExcept (runHostObserved p "copy_pair" [.bytes ⟨bytes⟩, .mutbytes ⟨#[7,8]⟩])
    unless r.ok == success && r.outputs.isEmpty && r.fault.isNone && views[1]!.data == expected do
      throw (IO.userError s!"incorrect status-only result: {repr r}")
  let one ← IO.ofExcept (runWordsObserved p "one" [41])
  unless one.outputs == [("out",42)] && one.word == some 42 do throw (IO.userError "single-word result changed")
  IO.println "host results: named words in declaration order, clean refusal/fault publication and surviving view writes passed"
