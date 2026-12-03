-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Native
import Vive.Compiler.Options
import Vive.Compiler.Rendered.Groups
import Vive.Core.Native.ScalarC.Export

/-! Match the public declaration to its worker in the actual exported
    translation unit. A transformed worker can use a typed reconstruction
    connected to the source by the same optimizer validator as a worker
    inspected in isolation. -/
namespace Vive.Compiler.Rendered
open Core Native.ScalarC

/-- The inputs to one call of the pure exporter inside an export group.
    The symbol group controls sharing of prepared tables. -/
structure Request where
  symbol : String
  symbols : List String := [symbol]
  placement : Vive.C.Placement := .external
  options : Vive.Compiler.ExportOptions := {}
  policy : Loops.PolicyFile := {}
  binding : Option Native.BorrowedABI.Request := none
  withInterface : Bool := false

def Request.emit (r : Request) (p : Checked) (root : String) : Result Vive.C.Export := do
  let o := r.options
  let emit ← Vive.Compiler.exporter p r.symbols o.trusted o.valueRoots r.policy o.optimizer
    o.workspaceRoots r.binding o.cBinding r.withInterface
  emit root r.symbol r.placement

def Request.embedded (r : Request) : Bool :=
  match r.placement with
  | .embedded _ => true
  | .external => false

def Request.prepare (r : Request) (graph : Checked) (root : String) : Result Native.Callable :=
  let o := r.options
  Native.prepareCallable graph root r.symbol r.embedded (o.valueRoots.contains r.symbol)
    r.policy o.optimizer (o.workspaceRoots.contains r.symbol) r.binding o.cBinding

def Request.abi (r : Request) : Vive.HostView.ABI :=
  if r.binding.isSome then .callbacks else .direct r.options.cBinding

def Request.lower (r : Request) (graph : Checked) (name : String) (proc : CheckedProc) : Result Native.Lowering :=
  let names := if r.embedded then embeddedPrefix r.symbol else "vv_"
  let copied := r.binding.isNone && proc.decl.args.head?.any (fun s => s.live && s.ty == .owner)
  Native.Lowering.prepare graph name names copied (admittedByteLoans := true)
    (policy := r.policy) (options := r.options.optimizer) (viewABI := r.abi)

/-- The graph and call contexts come from one deferred lowering.
    A direct proof can skip preparation altogether. -/
structure Candidate where
  graph : Thunk (Result Checked)
  choices : Thunk (List Optimization.Worker)

def Candidate.from (l : Thunk (Result Native.Lowering)) : Candidate where
  graph := Thunk.mk fun _ => l.get.map (·.graph)
  choices := Thunk.mk fun _ => l.get.toOption.elim [] Optimization.choices

def Request.candidate (r : Request) (source : Checked) (root : String) :=
  Candidate.from (Thunk.mk fun _ => (r.prepare source root).map (·.lowering))

inductive Path (source : Checked) (root : String) : Checked → (mode : Optimization.Assumptions := .frame) → Type where
  | direct : Path source root source mode
  | optimized (proof : Optimization.Certificate source target root mode) : Path source root target mode

def Path.isDirect : Path source root target mode → Bool
  | .direct => true
  | .optimized _ => false

/-- Evidence about the complete functions returned by a particular emitter. -/
structure Artifact (source : Checked) (root : String) (output : Result C.Export) (family : BodyFamily := Bodies)
    (mode : Optimization.Assumptions := .frame) where
  product : C.Export
  emitted : output = .ok product
  original : CheckedProc
  found : source.findProc? root = some original
  target : Checked
  path : Path source root target mode
  call : PublicImage target root product family
  typed : ∃ notes, Typing.WellTyped target root notes

abbrev Inspector (family : BodyFamily) (name : String) :=
  ∀ (p : Checked) (sym : String) (u : C.TranslationUnit) (n : Typing.Notes),
    Result (Typing.WellTyped p name n → Image p name sym u (family p name sym u))

abbrev Layout (family : BodyFamily) :=
  ∀ {p name sym u q w}, family p name sym u q w → Workers.Signature q w

/-- Read the complete definitions. If the input graph does not already
    describe the C worker, try the graph after optimization. -/
def readArtifactWith (source : Checked) (root : String) (output : Result C.Export)
    (optimized : Thunk (Result Checked)) (reader : Inspector family root) (layout : Layout family)
    (types := Typing.certify source root) (choices : Thunk (List Optimization.Worker) := Thunk.pure [])
    (mode := Optimization.Assumptions.frame) : Result (Artifact source root output family mode) := do
  match output with
  | .error why => throw why
  | .ok product =>
    let w ← wrapper product
    let inspect := fun graph n => reader graph w.adapter.target product.unit n
    if let .ok t := types then
      if let .ok direct := inspect source t.val then
        let img := direct t.property
        let call ← w.attachWith img (layout img.certificate)
        return ⟨product,rfl,call.image.proc,call.image.selected,source,.direct,call,t.val,t.property⟩
    let chain ← composeWith source (← optimized.get) root w.adapter.target product.unit inspect choices.get mode
    let img := chain.image chain.target.checked.typed
    let call ← w.attachWith img (layout img.certificate)
    return ⟨product,rfl,chain.original,chain.selected,chain.target.graph,.optimized chain.optimization,
      call,_,chain.target.checked.typed⟩

def readArtifact (source : Checked) (root : String) (output : Result C.Export)
    (optimized : Thunk (Result Checked)) (types := Typing.certify source root)
    (choices : Thunk (List Optimization.Worker) := Thunk.pure []) (mode := Groups.Mode.single) :
    Result (Artifact source root output mode.family) :=
  readArtifactWith source root output optimized (mode.read · root) Bodies.signature types choices

abbrev ExportCall (input source : Checked) (root : String) (req : Request) (mode := Groups.Mode.single) :=
  Artifact source root (req.emit input root) mode.family

def readExport (input source : Checked) (root : String) (req : Request)
    (types := Typing.certify source root) (mode := Groups.Mode.single) : Result (ExportCall input source root req mode) :=
  let plan := req.candidate source root
  readArtifact source root (req.emit input root) plan.graph types plan.choices mode

end Vive.Compiler.Rendered
