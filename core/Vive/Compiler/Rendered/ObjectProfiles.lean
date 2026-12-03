-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectExports
import Vive.C.Preprocessor.Projection
import Vive.C.Objects.Motion.Unit

namespace Vive.Compiler.Rendered.ObjectProfiles
open Core
open C.Preprocessor (Settings Defines)
open C.Preprocessor.Projection (specialize)

structure Workers (p : Checked) (l : Native.Lowering) (root : String) (product : C.TranslationUnit) where
  unit : Bool → C.TranslationUnit
  selected : ∀ fast, specialize fast product = some (unit fast)
  baseline : ObjectWorkers.Certificate p l root (unit false)
  linked : ∀ fast, C.Objects.Motion.Linked (unit fast) (unit false)

def inspect (p : Checked) (l : Native.Lowering) (root : String) (product : C.TranslationUnit) :
    Result (Workers p l root product) := do
  match lo : specialize false product, hi : specialize true product with
  | some cold,some hot =>
    let normal ← ObjectWorkers.inspect p l root cold
    let t := C.Objects.Machine.Index.prepare cold
    let low ← C.Objects.Motion.validate t t
    let high ← C.Objects.Motion.validate (C.Objects.Machine.Index.prepare hot) t
    return {
      unit := fun fast => if fast then hot else cold
      selected := by intro f; cases f <;> assumption
      baseline := normal
      linked := by
        intro f
        cases f with
        | false => exact low.down
        | true => exact high.down }
  | _,_ => throw "unrecognized conditional worker definition"

theorem Workers.configured (w : Workers p l root product) (cfg : Settings) (defs : Defines) :
    C.Preprocessor.Projection.source cfg defs product = some (w.unit (C.Preprocessor.Speed.enabled defs)) := by
  rw [C.Preprocessor.Projection.selected,w.selected]

structure Emission (p : Checked) (l : Native.Lowering) (root : String) where
  compiled : Emitted l
  workers : Workers p l root compiled.unit

def verifyWorkers (p : Checked) (l : Native.Lowering) (root : String) : Result (Emission p l root) := do
  let emitted ← Emitted.read l
  return ⟨emitted,← inspect p l root emitted.unit⟩

/-- The public wrapper of every selected profile has the same
    parameters, pointer guards, worker call and publication order. -/
structure Export (p : Checked) (l : Native.Lowering) (root symbol : String) (action : Result C.Export) where
  raw : C.Export
  emitted : action = .ok raw
  workers : Workers p l root raw.unit
  wrapper : ObjectExports.Entry workers.baseline symbol
  parses : ∀ fast, C.Objects.Public.wrapper (workers.unit fast) symbol = some wrapper.header

def readArtifact (p : Checked) (l : Native.Lowering) (root symbol : String) (action : Result C.Export) :
    Result (Export p l root symbol action) :=
  match action with
  | .error why => .error why
  | .ok raw => do
    let w ← inspect p l root raw.unit
    let hdr ← ObjectExports.readEntry w.baseline symbol
    if both : ∀ fast, C.Objects.Public.wrapper (w.unit fast) symbol = some hdr.header then
      return ⟨raw,rfl,w,hdr,both⟩
    throw "a conditional wrapper has a different public ABI"

abbrev Export.cold (e : Export p l root sym action) := {e.raw with unit := e.workers.unit false}
def Export.base (e : Export p l root sym action) : ObjectExports.Artifact p l root sym (.ok e.cold) :=
  ⟨e.cold,rfl,e.workers.baseline,e.wrapper⟩

structure Issued (r : Request) (input : Checked) (name : String) where
  source : Checked
  selected : Objects.specialize r input name = .ok source
  callable : Native.Callable
  prepared : r.prepare source name = .ok callable
  artifact : Export source callable.lowering name r.symbol (r.emit input name)

def verify (req : Request) (input : Checked) (name : String) : Result (Issued req input name) :=
  match sel : Objects.specialize req input name with
  | .error why => .error why
  | .ok g =>
    match prep : req.prepare g name with
    | .error why => .error why
    | .ok v => do return ⟨g,sel,v,prep,← readArtifact g v.lowering name req.symbol (req.emit input name)⟩

end Vive.Compiler.Rendered.ObjectProfiles
