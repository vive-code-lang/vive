-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Results
import Vive.Core.Native.ScalarC.Unit

/-! Select the extra rules used to check a scalar worker group
    against the supplied C translation unit. -/
namespace Vive.Compiler.Rendered.Groups
open Core Native.ScalarC

/-- How many Core instructions can a single labeled C block implement? -/
inductive Mode where
  | single | paired | tables (size : Nat)

def Mode.width : Mode → Nat
  | .single => 1
  | .paired => 2
  | .tables size => max 2 size

def Mode.fused? (g : Checked) : Option Mode :=
  let size := g.procs.foldl (fun n q => if (ResultTables.plan q).isEmpty then n else max n q.code.size) 0
  if size > 0 then some (.tables size) else if g.procs.any Product.hasPair then some .paired else none

theorem Mode.positive (m : Mode) : 0 < m.width := by cases m <;> simp [width] <;> omega

abbrev Mode.rules : Mode → Group.Extra p texts
  | .single => Group.Closed
  | .paired => Product.rule
  | .tables n => Results.rule n

def Mode.inspect (p : Checked) (root symbol : String) (unit : C.TranslationUnit) (notes : Typing.Notes) :
    (mode : Mode) → Result (Group.Image p root symbol unit notes mode.rules)
  | .single => Group.inspectUnit p root symbol unit notes
  | .paired => Product.inspect p root symbol unit notes
  | .tables n => Results.inspect n p root symbol unit notes

abbrev Mode.family (mode : Mode) : BodyFamily :=
  fun p name sym u q w => Bodies p name sym u q w mode.rules

def Mode.read (mode : Mode) (p : Checked) (name sym : String) (u : C.TranslationUnit) (n : Typing.Notes) :
    Result (Typing.WellTyped p name n → UnitImage p name sym u mode.rules) :=
  match mode with
  | .single => inspectBodies p name sym u n
  | m => do
    let g ← Mode.inspect p name sym u n m
    return fun typed => .linked g typed

end Vive.Compiler.Rendered.Groups
