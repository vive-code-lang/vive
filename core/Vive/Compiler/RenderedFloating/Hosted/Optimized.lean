-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.RenderedFloating
import Vive.Compiler.RenderedFloating.Hosted
import Vive.Compiler.RenderedFloating.Hosted.Export
import Vive.Core.Native.FloatingC.Hosted.Catalog

/-!
# Recovering a typed candidate for an optimized numerical worker

The ordinary optimizer validator establishes by-value correspondence
for the selected source and a typed reconstruction of the candidate
graph. The comparison includes the same argument types and entry
modes, the original numerical signatures, and the inclusion of all
target word providers in the original registry. Both worker and public
readers connect their proof to the same issued unit.
-/

namespace Vive.Compiler.RenderedFloating.Hosted

open Core
open Native.FloatingC.Hosted (Source Subset)

structure Comparison (p q : Checked) (root : String) (target : CheckedProc) where
  original : CheckedProc
  selected : p.findProc? root = some original
  optimizer : Optimization.Certificate p q root .byValue
  parameters : SameParameters original.decl target.decl
  source : Native.FloatingC.Hosted.Source p
  providers : Native.FloatingC.Hosted.Subset p q

structure Optimized (p : Checked) (root : String) (V : Checked → Type) (proc : ∀ {q}, V q → CheckedProc) where
  target : Checked
  artifact : V target
  proof : Comparison p target root (proc artifact)

private abbrev Pairing := CheckedProc × C.Floating.Worker

/-- Propose literal-arm fusion only at the corresponding parsed C
    assignment. Reading each actual call identifies the right child
    definition even when the lowering specialized its symbol. -/
private def literals (p : Checked) (root symbol : String) (bodies : Thunk (Native.FloatingC.Group.Member.Index texts)) :
    Option Checked := do
  guard (p.procs.any fun q => q.code.any fun
    | .step (.cmp ..) y n => (LiteralBranches.find? q y n).isSome
    | _ => false)
  let index := bodies.get
  let read : String × String → Option Pairing := fun (name,sym) => do
    return (← p.findProc? name, ← index.get (·.name) sym)
  let calls : Option Pairing → List (String × String) := fun
    | none => []
    | some (q,w) => q.code.toList.zipIdx.filterMap fun
      | (.step (.call ..) ..,pc) => (Native.FloatingC.Flow.request? q w pc).map (·.key)
      | _ => none
  let add (all : List CheckedProc) (f : Option Pairing) := Id.run do
    let some (q,w) := f | return all
    let written := fun pc => (w.fetch (C.label pc)).any fun
      | .transfer {rhs:=.integer _,..} => true
      | _ => false
    match Rendered.Literals.assignments q written with
    | none => return all
    | some q => return q :: all
  let found ← (Analysis.Reachable.foldFromRoots [(root,symbol)] read (.ok ∘ calls) add []).toOption
  Rendered.Decisions.substitute p found.value

def compare (p q : Checked) (root symbol : String) (u : C.TranslationUnit) {V : Checked → Type}
    (proc : ∀ {q}, V q → CheckedProc) (check : (r : Checked) → Result (V r)) (choices : List Optimization.Worker)
    (bodies : Thunk (Native.FloatingC.Group.Member.Index u.definitions) := .mk fun _ => .prepare _ u.definitions) :
    Result (Optimized p root V proc) := do
  let candidate := (literals q root symbol bodies).getD q
  let chain ← Rendered.composeWith p candidate root symbol u (fun r _ => check r) choices .byValue
  let g := chain.target.graph
  let actual := proc chain.image
  if h : SameParameters chain.original.decl actual.decl ∧ Native.FloatingC.Hosted.Source p ∧
      Native.FloatingC.Hosted.Subset p g then
    return ⟨g,chain.image,chain.original,chain.selected,chain.optimization,h.1,h.2.1,h.2.2⟩
  else throw "incompatible parameter or provider declarations in the optimized numeric graph"

abbrev WorkerComparison (p : Checked) (l : Native.Lowering) (n : String) :=
  Optimized p n (fun t => Issued t l n) (fun a => a.image.proc)

abbrev PublicComparison (p : Checked) (n : String) (out : Result C.Export) :=
  Optimized p n (fun t => IssuedExport t n out) (fun a => a.call.image.proc)

def compareWorker (p : Checked) (l : Native.Lowering) (n : String) (product := Workers.read l) :
    Result (WorkerComparison p l n) := do
  let code ← product
  compare p l.graph n (l.toModule.symbol n) code.unit (fun a => a.image.proc)
    (fun graph => inspect graph l n (.ok code)) (Optimization.choices l) (.pure code.bodies)

def comparePublic (p q : Checked) (name : String) (out : Result C.Export) (choices : List Optimization.Worker := []) :
    Result (PublicComparison p name out) := do
  let product ← out
  let some wrapper := Native.FloatingC.Export.locate? product | throw "missing public mixed wrapper"
  compare p q name wrapper.adapter.call.target product.unit (fun a => a.call.image.proc) (readPublic · name out) choices

def changedExport (input source : Checked) (root : String) (req : Rendered.Request) :
    Result (PublicComparison source root (req.emit input root)) := do
  let l := (← req.prepare source root).lowering
  comparePublic source l.graph root (req.emit input root) (Optimization.choices l)

end Vive.Compiler.RenderedFloating.Hosted
