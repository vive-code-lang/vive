-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Export
import Vive.Core.Native.ObjectC.Unit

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
    Native.ObjectC.Check (Artifact r p name action) := do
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

def verify (r : Request) (input : Checked) (name : String) : Native.ObjectC.Check (Issued r input name) :=
  match sel : specialize r input name with
  | .error why => .error ⟨name,none,why⟩
  | .ok graph => do return ⟨graph,sel,← readArtifact r graph name (r.emit input name)⟩

variable {f : Optimizer.Workers.Frame}

/-- The local statement theorem at the labeled block of the complete
    public export returned by the normal compiler path. -/
theorem Issued.exec (c : Issued r input name) (frame : f ∈ c.artifact.callable.lowering.workerFrames)
    (flow : f.proc.reachable = .ok rows) (hit : (.step (.object op) y n,pc) ∈ rows)
    (inputs : Operands (Native.ScalarC.homes (c.artifact.callable.lowering.emitter f)) env slots m op) :
    let l := c.artifact.callable.lowering
    let defs := c.artifact.product.unit.definitions
    let sym := l.toModule.symbol f.proc.decl.name
    ∃ s : Captured (l.emitter f) defs sym pc op y n,
      Paired policy (Native.ScalarC.homes (l.emitter f)) (C.label y) (C.label n) slots m op
        (Vive.C.Objects.execAt defs sym (C.label pc) s.emitted.certificate.ctx env m.regions) := by
  obtain ⟨s⟩ := c.artifact.captures.site frame flow hit
  exact ⟨s,s.exec inputs⟩

theorem Artifact.step (c : Artifact req graph root action) (frame : f ∈ c.callable.lowering.workerFrames)
    (code : f.proc.reachable = .ok rows) (site : (.step (.object op) y n,pc) ∈ rows)
    (inputs : Operands (Native.ScalarC.homes (c.callable.lowering.emitter f)) env slots m op) :
    Paired policy (Native.ScalarC.homes (c.callable.lowering.emitter f)) (C.label y) (C.label n) slots m op
      (Vive.C.Objects.step c.product.unit (c.callable.lowering.toModule.symbol f.proc.decl.name) (C.label pc) env m.regions) :=
  c.captures.step frame code site inputs

end Vive.Compiler.Rendered.Objects
