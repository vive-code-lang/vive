-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Renderer.Floating.Ambient.File

open ViveProofs.Renderer.Floating.Ambient

run_cmd do
  let files ← Vive.Source.load "../../core/tests/integration/ambient_f32/operations.vive"
  let c ← IO.ofExcept (certifyFile files "evaluate")
  IO.println s!"Certified {c.issued.leaves.length} ambient leaves in the selected evaluate worker."
  let operations := ["add","sub","mul","div","eq","ne","lt","le","gt","ge","sqrt","rint","fma",
    "from_i32","from_i64","from_u32","from_u64","trunc_i32","trunc_i64","trunc_u32","trunc_u64"]
  let mut count := 0
  for p in [Vive.IEEE.Precision.binary32, .binary64] do
    let convert := if p = .binary32 then "from_f64" else "from_f32"
    for opcode in convert :: operations do
      let tag := p.spelling ++ "." ++ opcode
      let some op := Vive.Core.AmbientOp.operation? tag | throwError "unknown {tag}"
      let names := (List.range (← IO.ofExcept op.inputs).length).map fun i => s!"x{i}"
      let decl := String.intercalate " " (← IO.ofExcept op.signature)
      let args := String.intercalate " " (names ++ ["result"])
      let text := s!"private ambient leaf {tag}\nproc evaluate in {decl} ok = result err =\n  call leaf {args} ?\n  return ok\nend\n"
      let files : Vive.Source.Files := { texts := [("leaf.vive",text)] }
      let t ← IO.ofExcept (certifyFile files "evaluate")
      unless t.issued.leaves.length = 1 do throwError "missing ambient {tag}"
      count := count + 1
  IO.println s!"Certified the representation checks and matching C definitions for {count} ambient single instructions."
