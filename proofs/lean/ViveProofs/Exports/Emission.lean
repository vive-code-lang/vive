-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Native
import Vive.Compiler.Options
import Vive.Core.Native.BoundsProof
import ViveProofs.Exports.Origins
import ViveProofs.Surface.Frontend

/-! The public exporter takes a checked input and the complete group of
    symbols. Trace one response through graph selection, origin checks,
    wrapper preparation and the emitted definitions. -/
namespace ViveProofs.Exports
open Vive.Core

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

/-- The public interface and the definitions of the export come from one
    callable, prepared with the same policy, ABI and options as the request. -/
structure Emission (r : Request) (source graph : Checked) (root : String)
    (entry : Native.Callable) (product : Vive.C.Export) : Prop where
  allowed : Authorized graph r.options.trusted
  prepared : r.prepare graph root = .ok entry
  symbol : product.symbol = r.symbol
  interface : product.toInterface = entry.wrapper.toInterface
  providers : product.providers = entry.providers
  runtime : product.runtime = entry.runtime
  definitions : let tables := PreparedTables.forExports source (r.symbols.length > 1)
    ∃ chosen, entry.lowering.definitions chosen tables (tables.mapSuccess LinearByteFold.Analysis.ofWords).find?
      [entry.wrapper.code] = .ok product.unit.definitions

private theorem rendered_defs (l : Native.Lowering)
    (ran : l.render chosen tables kernels wrappers = .ok workers) :
    l.definitions chosen tables kernels wrappers = .ok workers.definitions := by
  obtain ⟨_, _, h⟩ := Result.bind_ok ran
  obtain ⟨_, got, done⟩ := Result.bind_ok h
  cases done
  exact got

/-- This also characterizes the request when it is one of many exports.
    Graph selection is independent of sibling symbols and cache layout. -/
theorem emission {r : Request} {p : Checked} (issued : r.emit p root = .ok product) :
    ∃ graph named entry, p.reachableNamed root = .ok (graph,named) ∧ Emission r p graph root entry product := by
  unfold Request.emit Vive.Compiler.exporter prepareExports at issued
  simp only [Surface.RootSelection.cached_eq, ite_self, pure_bind] at issued
  obtain ⟨⟨graph,named⟩,selected,issued⟩ := Result.bind_ok issued
  obtain ⟨_,foreign,issued⟩ := Result.bind_ok issued
  obtain ⟨_,native,issued⟩ := Result.bind_ok issued
  have allowed : Authorized graph r.options.trusted := (authorized_iff ..).mpr ⟨foreign,native⟩
  cases placed : r.placement <;> rw [placed] at issued
  all_goals
    obtain ⟨entry,prepared,issued⟩ := Result.bind_ok issued
    obtain ⟨workers,rendered,issued⟩ := Result.bind_ok issued
    obtain ⟨_,_,made⟩ := Result.bind_ok issued
    cases made
    have defs := rendered_defs _ rendered
    refine ⟨graph,named,entry,selected,allowed,?_,rfl,rfl,rfl,rfl,_,defs⟩
    simpa only [Request.prepare, Request.embedded, placed] using prepared

theorem selected {s : Surface.Selected input src catalog root} {r : Request}
    (issued : r.emit input root = .ok product) :
    ∃ entry, Emission r input s.graph root entry product := by
  obtain ⟨_,_,entry,ok,linked⟩ := emission issued
  cases Except.ok.inj (ok.symm.trans s.reachableNamed)
  exact ⟨entry, linked⟩

private theorem wrapper_included (l : Native.Lowering)
    (ok : l.definitions chosen tables kernels wrappers = .ok definitions) :
    ∀ x ∈ wrappers, x ∈ definitions := by
  unfold Native.Lowering.definitions Native.WorkerBody.render at ok
  generalize l.planWorkers _ _ = plan at ok
  rcases plan with ⟨read,workers⟩
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,done⟩ := Result.bind_ok ok
  cases done
  intro x hx
  simp [hx]

/-- Every supplied public adapter appears as a complete definition
in the lowering's translation unit. -/
theorem rendered_wrapper (l : Native.Lowering)
    (ran : l.render chosen tables kernels wrappers = .ok unit)
    (present : code ∈ wrappers) : code ∈ unit.definitions :=
  wrapper_included l (rendered_defs l ran) _ present

theorem Emission.wrapper (h : Emission r source graph root entry product) :
    entry.wrapper.code ∈ product.unit.definitions := by
  obtain ⟨_,issued⟩ := h.definitions
  exact wrapper_included _ issued _ (List.mem_cons_self ..)

def Request.abi (r : Request) : Vive.HostView.ABI :=
  if r.binding.isSome then .callbacks else .direct r.options.cBinding

def Request.lower (r : Request) (graph : Checked) (name : String) (proc : CheckedProc) : Result Native.Lowering :=
  let names := if r.embedded then embeddedPrefix r.symbol else "vv_"
  let copied := r.binding.isNone && proc.decl.args.head?.any (fun s => s.live && s.ty == .owner)
  Native.Lowering.prepare graph name names copied (admittedByteLoans := true)
    (policy := r.policy) (options := r.options.optimizer) (viewABI := r.abi)

/-- Resolve the root and worker graph used inside the emitted callable. -/
theorem Emission.lowered {q : CheckedProc} (h : Emission r source graph name entry product)
    (resolved : graph.findProc? name = some q) :
    r.lower graph name q = .ok entry.lowering := by
  have prepared := h.prepared
  unfold Request.prepare Native.prepareCallable at prepared
  have hit : Native.lookupProc graph name = .ok q := by
    simp only [Native.lookupProc, ← Checked.findProc?_eq, resolved]
    rfl
  obtain ⟨_, found, prepared⟩ := Result.bind_ok prepared
  cases Except.ok.inj (hit.symm.trans found)
  unfold Request.lower Request.abi
  cases b : r.binding <;> cases c : r.options.cBinding <;>
    simp only [b, c, pure_bind, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte] at prepared ⊢
  all_goals try contradiction
  all_goals
    obtain ⟨l, got, prepared⟩ := Result.bind_ok prepared
    suffices entry.lowering = l by rw [this]; exact got
    clear h got hit resolved
    repeat' first | obtain ⟨_, _, prepared⟩ := Result.bind_ok prepared | split at prepared | cases prepared <;> rfl

/-- The lowered workers have the graph of the actual optimizer invocation,
    together with its routed accesses and issued bounds evidence. -/
theorem Emission.optimized {q : CheckedProc} (h : Emission r source graph name entry product)
    (resolved : graph.findProc? name = some q) :
    ∃ pr, let ctx : EffectContext := { lookup := fun _ => CallSummary.unknown, isCallback := r.abi.isCallback }
      Optimizer.run graph name true r.policy r.options.optimizer ctx = .ok pr ∧
        entry.lowering.graph = pr.graph ∧ Native.Bounds.Provenance entry.lowering name ctx := by
  have chosen := h.lowered resolved
  unfold Request.lower at chosen
  exact Native.Bounds.prepared_program chosen

end ViveProofs.Exports
