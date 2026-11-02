import Vive.Compiler.Load
import Vive.Core.Optimize.Pipeline
open Vive.Core

def selected (f : CheckedProc) : Bool :=
  f.decl.byteMap.isSome || ["wav_swap8", "wav_swap16", "wav_swap24", "wav_swap32"].any (fun name => f.decl.name.endsWith name)

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected WAVE source")
  let p ← Vive.Compiler.load file
  for f in p.procs do
    if selected f then
      IO.println s!"loaded {f.decl.name} map={f.decl.byteMap.isSome} code={f.code.size} identity={(IdentityMap.analyze p f).isSome} packed={(PackedLane.analyze p f).isSome}"
  let retained := InputPlan.analyze p
  let folded := {p with procs := p.procs.map (fun f => Optimizer.constants f retained)}
  for f in folded.procs do
    if selected f then
      IO.println s!"constant-folded {f.decl.name} identity={(IdentityMap.analyze folded f).isSome} packed={(PackedLane.analyze folded f).isSome}"
      let some old := p.procs.find? (fun old => old.decl.name == f.decl.name) | continue
      for i in [:f.code.size] do
        if reprStr old.code[i]! != reprStr f.code[i]! then IO.println s!"changed {f.decl.name} {i} {reprStr old.code[i]!} => {reprStr f.code[i]!}"
  let optimized ← IO.ofExcept (Optimizer.run p "wav_swap_pcm")
  for f in optimized.procedures do
    if selected f.proc then
      IO.println s!"optimized {f.proc.decl.name} map={f.proc.decl.byteMap.isSome} code={f.proc.code.size} identity={f.patterns.identity.isSome} packed={f.patterns.packed.isSome}"
