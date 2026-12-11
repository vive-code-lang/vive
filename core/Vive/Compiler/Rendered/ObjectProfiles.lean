-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.ObjectExports
import Vive.C.Preprocessor.Projection
import Vive.C.Objects.Motion.Unit

namespace Vive.Compiler.Rendered.ObjectProfiles
open Core
open C.Preprocessor (Settings Defines)
open C.Preprocessor.Projection (specialize)

abbrev Relation := ∀ {p l root}, (unit : Bool → C.TranslationUnit) →
  ObjectWorkers.Certificate p l root (unit false) → Prop

abbrev motion : Relation := fun unit _ => ∀ fast, C.Objects.Motion.Linked (unit fast) (unit false)

/-- Both conditional parses and the ordinary worker they are compared with. -/
structure Prepared (p : Checked) (l : Native.Lowering) (root : String) (product : C.TranslationUnit) where
  unit : Bool → C.TranslationUnit
  selected : ∀ fast, specialize fast product = some (unit fast)
  baseline : ObjectWorkers.Certificate p l root (unit false)

structure Workers (p : Checked) (l : Native.Lowering) (root : String) (product : C.TranslationUnit)
    (rel : Relation := motion) extends Prepared p l root product where
  linked : rel unit baseline

abbrev Reader (rel : Relation) := ∀ {p l root} (unit : Bool → C.TranslationUnit)
  (c : ObjectWorkers.Certificate p l root (unit false)), Result (PLift (rel unit c))

def prepare (p : Checked) (l : Native.Lowering) (root : String) (product : C.TranslationUnit) :
    Result (Prepared p l root product) := do
  match lo : specialize false product, hi : specialize true product with
  | some cold,some hot =>
    let normal ← ObjectWorkers.inspect p l root cold
    let unit := fun (fast : Bool) => if fast then hot else cold
    return ⟨unit,by intro f; cases f <;> assumption,normal⟩
  | _,_ => throw "unrecognized conditional worker definition"

def Prepared.inspect {rel : Relation} (t : Prepared p l root product) (read : Reader rel) :
    Result (Workers p l root product rel) := do
  let linked ← read t.unit t.baseline
  return ⟨t,linked.down⟩

def inspectWith {rel : Relation} (read : Reader rel) (p : Checked) (l : Native.Lowering) (root : String)
    (product : C.TranslationUnit) : Result (Workers p l root product rel) := do
  (← prepare p l root product).inspect read

def readMotion : Reader motion := fun unit _ => do
  let t := C.Objects.Machine.Index.prepare (unit false)
  let low ← C.Objects.Motion.validate t t
  let high ← C.Objects.Motion.validate (C.Objects.Machine.Index.prepare (unit true)) t
  return ⟨by
    intro f
    cases f with
    | false => exact low.down
    | true => exact high.down⟩

abbrev inspect := inspectWith readMotion

theorem Workers.configured {rel : Relation} (w : Workers p l root product rel) (cfg : Settings) (defs : Defines) :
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
structure Export (p : Checked) (l : Native.Lowering) (root symbol : String) (action : Result C.Export)
    (rel : Relation := motion) where
  raw : C.Export
  emitted : action = .ok raw
  workers : Workers p l root raw.unit rel
  wrapper : ObjectExports.Entry workers.baseline symbol
  parses : ∀ fast, C.Objects.Public.wrapper (workers.unit fast) symbol = some wrapper.header

def Prepared.entry {rel : Relation} (raw : C.Export) (t : Prepared p l root raw.unit) (symbol : String)
    (read : Reader rel) : Result (Export p l root symbol (.ok raw) rel) := do
  let w ← t.inspect read
  let hdr ← ObjectExports.readEntry w.baseline symbol
  if both : ∀ fast, C.Objects.Public.wrapper (w.unit fast) symbol = some hdr.header then
    return ⟨raw,rfl,w,hdr,both⟩
  throw "a conditional wrapper has a different public ABI"

def readWith {rel : Relation} (read : Reader rel) (p : Checked) (l : Native.Lowering) (root symbol : String)
    (action : Result C.Export) : Result (Export p l root symbol action rel) :=
  match action with
  | .error why => .error why
  | .ok raw => do (← prepare p l root raw.unit).entry raw symbol read

abbrev readArtifact := readWith readMotion

abbrev Export.cold {rel : Relation} (e : Export p l root sym action rel) := {e.raw with unit := e.workers.unit false}
def Export.base {rel : Relation} (e : Export p l root sym action rel) : ObjectExports.Artifact p l root sym (.ok e.cold) :=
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
