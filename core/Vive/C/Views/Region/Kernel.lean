-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Samples

/-!
Read the whole native data function. Each role in the loop has distinct storage. The result expression reads exactly the named floating locals and writes its temporary before the back edge. A carrier conversion and one pointer store complete the function.
-/

namespace Vive.C.Views.Region

open IEEE Floating.Ambient.Reader

namespace Parser

private def computation (s : Scope) (sum : Nat) (reads : List Sample) (captured : List Nat) : Read (Nat × Expression) := do
  let result ← float s
  punct "="
  let names := (sum :: reads.map Sample.value ++ captured).map (fun i => s!"v{i}")
  let scope_ : Floating.Ambient.Formula.Scope := ⟨s.p,List.replicate names.length (.fp s.p),some names⟩
  let expr ← Floating.Ambient.Formula.checked scope_ .number
  expect s!"; v{sum} = v{result};"
  return (result,expr)

private def exitValue (s : Scope) (accum : Nat) : Read (Nat × Bool) := do
  let i ← index
  let rhs := s!"v{accum}"
  let typed := s.locals.contains (.scalar s.p,i)
  if !typed then inside s.locals .word i
  let convert := fun v => toBits s.p ++ "(" ++ v ++ ")"
  expect ("= " ++ (if typed then rhs else convert rhs) ++ ";")
  finishLabel
  inside s.params (.output (if typed then s.p else .binary64)) i
  let v := s!"v{i}"
  expect (s!"*out{i} = " ++ (if typed then convert v else v) ++ ";")
  finished
  return (i,typed)

private def loopStart (s : Scope) : Read (Nat × Integer × Nat) := do
  let (rank,start) ← initRank s.params
  inside s.locals .word rank
  expect s!"while (v{rank} <"
  let limit ← place s.params .word
  expect ") {"
  return (rank,start,limit)

private def loopBody (s : Scope) (rank accum : Nat) (captured : List Nat) : Read (List Sample × Nat × Expression) := do
  let reads ← samples s rank
  let (result,expr) ← computation s accum reads captured
  advance rank
  punct "}"
  return (reads,result,expr)

def roles (d : Data) : List Nat :=
  [d.accumulator,d.nextValue,d.rank,d.output] ++ d.samples.flatMap (fun r => [r.offset,r.raw,r.value] ++ (r.shift.map (·.dest)).toList)

def data (p : Precision) (alias : String) : Read Data := do
  let (fn,params) ← declaration
  let s ← scope p alias params
  let (accum,seed) ← initial s
  let (rank,start,limit) ← loopStart s
  let captured := params.filterMap (fun (k,i) => if k == .scalar p && seed != .port i then some i else none)
  let (reads,result,expr) ← loopBody s rank accum captured
  let (out,typed) ← exitValue s accum
  let d := Data.mk fn params p seed rank start limit reads captured expr accum result out typed
  guard (unique (roles d))
  return d

def kernel (p : Precision) : Read Kernel := do
  let alias ← packedAlias p
  let preflight ← shape
  keyword "VV_IEEE_NATIVE_BEGIN"
  let body ← data p alias
  keyword "VV_IEEE_NATIVE_END"
  return ⟨preflight,body⟩

def parseKernel := complete (kernel .binary32 <|> kernel .binary64)

end Parser

end Vive.C.Views.Region
