-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Matrix.ShapeParser
import Vive.C.Views.Region.Entry

/-!
# The packed input, numerical expression and row store

Shape and data use identical row and column geometry. The first
byte pointer supplies the read-only input. The second receives
one typed alias store after the complete inner loop. Parsing
retains the independently selected endian conversion for each.
-/

namespace Vive.C.Views.Region.Matrix

open Floating.Ambient.Reader
open Region.Parser (expect index unique word)
open IEEE

namespace Reader

private def matrixParams : Params := [(.data,0),(.data,1),(.word,2),(.word,3)]

private def dataHeader (ordered : Bool) (p : Precision) (alias : String) (g : Geometry) : Read (String × Region.Parser.Scope) := do
  keyword "VV_IEEE_NATIVE_BEGIN"
  if ordered then keyword "ordered_function"
  let fn ← header
  expect "(const uint8_t *p0, uint8_t *p1, uint64_t v2, uint64_t v3) {"
  let scope ← Region.Parser.scope p alias matrixParams
  guard ((4::g.positions).all (fun i => scope.locals.contains (.word,i)))
  return (fn,scope)

private def enter (pos len : Nat) (ordered := false) : Read Unit := do
  expect s!"v{pos} = UINT64_C(0);"
  if ordered then keyword "ordered_loop"
  expect s!"while (v{pos} < v{len})"
  punct "{"

private def source (ordered : Bool) (s : Region.Parser.Scope) (g : Geometry) : Read (UInt64 × Nat × Sample) := do
  enter g.row 2
  let (acc,.literal seed) ← Region.Parser.initial s | failure
  enter g.column 3 ordered
  let (b,k) ← position g.row g.column
  guard (b = g.base ∧ k = g.position)
  let load ← Region.Parser.element s k
  guard (load.stream = 0 ∧ load.offset = g.offset)
  return (seed,acc,← Region.Parser.castSample s load)

private def term (s : Region.Parser.Scope) (g : Geometry) (sum val : Nat) : Read (Nat × Expression) := do
  let result ← Region.Parser.float s
  punct "="
  let names := [s!"v{sum}",s!"v{val}"]
  let expr ← Floating.Ambient.Formula.checked ⟨s.p,[.fp s.p,.fp s.p],some names⟩ .number
  expect s!"; v{sum} = v{result};"
  Region.Parser.advance g.column
  punct "}"
  return (result,expr)

private def output (s : Region.Parser.Scope) (g : Geometry) (sum : Nat) : Read (Bool × Nat) := do
  let elt ← Region.Parser.indexed "e"
  guard (elt ∈ s.saved)
  expect s!"= v{g.row}; v{g.dest} = v{g.row} * UINT64_C({bytes s.p});"
  let w ← Region.Parser.place s.locals .word
  expect s!"= {Region.Parser.toBits s.p}(v{sum}); (({s.alias} *)(void *)p1)[e{elt}] ="
  let big ← (keyword "VV_LITTLE_WORD" *> pure false) <|> (keyword "VV_BIG_WORD" *> pure true)
  expect s!"({s.p.width}, v{w});"
  Region.Parser.advance g.row
  punct "}"
  return (big,w)

def startData (ordered : Bool) (p : Precision) (alias req : String) (g : Geometry) (shape : Shape) : Read (Kernel × Region.Parser.Scope) := do
  let (fn,s) ← dataHeader ordered p alias g
  let (seed,accum,load) ← source ordered s g
  let (tmp,expr) ← term s g accum load.value
  let (big,raw) ← output s g accum
  guard (unique ([4,accum,load.raw,load.value,tmp,raw] ++ g.positions))
  return (⟨shape,g,req,fn,p,load.big,big,load.raw,load.value,accum,tmp,raw,seed,expr⟩,s)

def finishData := expect "v4 = v2; goto finished; finished: return true; } VV_IEEE_NATIVE_END"

def parse (p : Precision) : Read Kernel := do
  let alias ← Region.Parser.packedAlias p
  let (req,g,shape) ← preflight
  let (k,_) ← startData false p alias req g shape
  finishData
  return k

def kernel := complete (parse .binary32 <|> parse .binary64)

private def param (i : Nat) (kind : Vive.C.Views.Kind) (pointer : Bool) : Variable :=
  ⟨s!"a{i}",⟨kind,pointer⟩,false,none⟩

def parameters := [param 0 (.bytes false) false,param 1 (.bytes true) false,param 2 .word false,param 3 .word false,param 4 .word true]

def dispatch (k : Kernel) := complete do
  expect "{ uint64_t result4; if ("
  keyword k.guardFn
  expect "(a0.len, a1.len, a2, a3, &result4)) { if (!"
  keyword k.dataFn
  expect "(a0.data, a1.data, a2, a3)) return false; (*a4) = result4; return true; } }"

end Reader

def accept (s : Sections) (ps : Vars) (k : Kernel) : Option {x // valid x} :=
  if h : valid k ∧ ps = Reader.parameters ∧ Reader.dispatch k s.decision = some () then
    some ⟨k,h.1⟩
  else none

def rows : Region.Reader valid := fun s ps => (Reader.kernel s.helpers).bind (accept s ps)

abbrev Entry := Named rows
def locate := named rows

end Vive.C.Views.Region.Matrix
