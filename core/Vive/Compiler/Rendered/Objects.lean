-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Request
import Vive.Core.Native.ObjectC.Unit
import Vive.C.Preprocessor.Projection

namespace Vive.Compiler.Rendered.Objects
open Core Native.ObjectC

/-- The supplied complete export contains the object blocks of the
    callable prepared for this request. Validation reparses its
    definitions under their actual generated symbols. -/
structure Artifact (r : Request) (p : Checked) (name : String) (action : Result C.Export) where
  product : C.Export
  emitted : action = .ok product
  callable : Native.Callable
  prepared : r.prepare p name = .ok callable
  captures : Covers callable.lowering product.unit

def readArtifact (r : Request) (p : Checked) (name : String) (action : Result C.Export) :
    Certification.Result (Artifact r p name action) := do
  match action with
  | .error why => .error ⟨name,none,why⟩
  | .ok export_ =>
    match h : r.prepare p name with
    | .error why => .error ⟨name,none,why⟩
    | .ok worker => return ⟨export_,rfl,worker,h,(← validate worker.lowering export_.unit).down⟩

/-- Source specialization used by the ordinary and batched exporters. -/
def specialize (r : Request) (input : Checked) (name : String) :=
  let reader : RootReader := if r.symbols.length > 1 then input.rootReader else ⟨input.reachableNamed⟩
  (reader.select name).map Prod.fst

structure Issued (r : Request) (input : Checked) (name : String) where
  source : Checked
  selected : specialize r input name = .ok source
  artifact : Artifact r source name (r.emit input name)

def verify (r : Request) (input : Checked) (name : String) : Certification.Result (Issued r input name) :=
  match sel : specialize r input name with
  | .error why => .error ⟨name,none,why⟩
  | .ok graph => do return ⟨graph,sel,← readArtifact r graph name (r.emit input name)⟩

/-- The reader certifies this callable against the request's actual export. -/
structure IssuedCallable (Evidence : Checked → Native.Lowering → String → String → Result C.Export → Type)
    (req : Request) (input : Checked) (name : String) where
  source : Checked
  selected : specialize req input name = .ok source
  callable : Native.Callable
  prepared : req.prepare source name = .ok callable
  artifact : Evidence source callable.lowering name req.symbol (req.emit input name)

@[inline] def verifyCallable (read : ∀ p l name symbol action, Result (Evidence p l name symbol action))
    (req : Request) (input : Checked) (name : String) : Result (IssuedCallable Evidence req input name) :=
  match sel : specialize req input name with
  | .error why => .error why
  | .ok g =>
    match prep : req.prepare g name with
    | .error why => .error why
    | .ok v => do return ⟨g,sel,v,prep,← read g v.lowering name req.symbol (req.emit input name)⟩

variable {f : Optimizer.Workers.Frame}

/-- The local statement theorem at the labeled block of the complete
    public export returned by the normal compiler path. -/
theorem Issued.exec (c : Issued r input name) (frame : f ∈ c.artifact.callable.lowering.workerFrames)
    (flow : f.proc.reachable = .ok rows) (hit : (.step (.object op) y n,pc) ∈ rows)
    (inputs : Operands (Native.ScalarC.homes (c.artifact.callable.lowering.emitter f)) env slots m op) :
    let l := c.artifact.callable.lowering
    let defs := c.artifact.product.unit.definitions
    let sym := (l.emitter f).toModule.symbol f.proc.decl.name
    ∃ s : Captured (l.emitter f) defs sym pc op y n,
      Paired policy (Native.ScalarC.homes (l.emitter f)) (C.label y) (C.label n) slots m op
        (Vive.C.Objects.execAt defs sym (C.label pc) s.emitted.certificate.ctx env m.regions) := by
  obtain ⟨s⟩ := c.artifact.captures.site frame flow hit
  exact ⟨s,s.exec inputs⟩

theorem Artifact.step (c : Artifact req graph root action) (frame : f ∈ c.callable.lowering.workerFrames)
    (code : f.proc.reachable = .ok rows) (site : (.step (.object op) y n,pc) ∈ rows)
    (inputs : Operands (Native.ScalarC.homes (c.callable.lowering.emitter f)) env slots m op) :
    Paired policy (Native.ScalarC.homes (c.callable.lowering.emitter f)) (C.label y) (C.label n) slots m op
      (Vive.C.Objects.step c.product.unit ((c.callable.lowering.emitter f).toModule.symbol f.proc.decl.name) (C.label pc) env m.regions) :=
  c.captures.step frame code site inputs

/-- Every active optimization profile contains the same certified object
    statements, independently of other blocks in the worker. -/
def Configured (l : Native.Lowering) (raw : C.TranslationUnit) :=
  ∀ cfg defs, ∃ u, C.Preprocessor.Projection.source cfg defs raw = some u ∧ Covers l u

def inspectProfiles (l : Native.Lowering) (root : String) (raw : C.TranslationUnit) :
    Certification.Result (PLift (Configured l raw)) := do
  match lo : C.Preprocessor.Projection.specialize false raw, hi : C.Preprocessor.Projection.specialize true raw with
  | some plain, some fast =>
    let baseline ← validate l plain
    let optimized ← validate l fast
    return ⟨by
      intro cfg defs
      rw [C.Preprocessor.Projection.selected]
      cases C.Preprocessor.Speed.enabled defs
      · exact ⟨plain,lo,baseline.down⟩
      · exact ⟨fast,hi,optimized.down⟩⟩
  | _,_ => throw ⟨root,none,"unrecognized conditional worker definition"⟩

theorem Configured.step (c : Configured l raw) (frame : f ∈ l.workerFrames)
    (code : f.proc.reachable = .ok rows) (site : (.step (.object op) y n,pc) ∈ rows)
    (inputs : Operands (Native.ScalarC.homes (l.emitter f)) env slots m op) :
    Paired policy (Native.ScalarC.homes (l.emitter f)) (C.label y) (C.label n) slots m op
      ((C.Preprocessor.Projection.source cfg defs raw).bind fun u =>
        Vive.C.Objects.step u ((l.emitter f).toModule.symbol f.proc.decl.name) (C.label pc) env m.regions) := by
  obtain ⟨_,selected,covered⟩ := c cfg defs
  rw [selected]
  exact covered.step frame code site inputs

end Vive.Compiler.Rendered.Objects
