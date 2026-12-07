-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Exchange
import ViveProofs.Optimization.BitDemand.Worklist.Native

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open Vive.Core.BitDemand (Formals)
open Native (WorkerPlan Lowering variantFrame)
open SSA.WordFacts (contextOf)
open WordFacts.Feedback (assumptions Unique)
open Renderer.ByteAccess.Demand (Chosen)

def Assigned (g : Checked) (fs : Formals) (p : Policy) (w : Optimizer.Procedure) :=
  Worker g w.proc ∧ w.bitDemand = (p.output fs w.proc).plan

abbrev Shared (g : Checked) (entry : String) (fs : Formals) (p : Policy) :=
  Governed g entry fs (Vive.Core.BitDemand.program g entry fs) p

abbrev formals (g : Checked) (entry : String) (opts : Optimizer.Options) (ctx : EffectContext) :=
  (assumptions g entry opts ctx).arguments

/-- A single set of mutually consistent call policies accounts for
all selected workers in this actual optimizer result. -/
theorem planned (ran : Optimizer.run src root fresh opts options ctx = .ok out) (unique : Unique out.graph) :
    let fs := formals out.graph root options ctx
    ∃ policy, Shared out.graph root fs policy ∧
      ∀ w ∈ out.procedures, w.proc.decl.nativeLeaf.isNone → Assigned out.graph fs policy w := by
  dsimp only
  rw [formals,assumptions,←Optimizer.run_effects ran]
  obtain ⟨pol,cert⟩ := governed unique root (Optimizer.wordInputs out.graph root out.effects options).arguments
  refine ⟨pol,cert,fun w mem live => ?_⟩
  have m : Worker out.graph w.proc := ⟨(CallBounds.planned (Optimizer.run_planned ran mem).1).1,live⟩
  exact ⟨m,(Optimizer.run_words ran mem).1.trans (cert.plans _ m)⟩

structure Lowered (l : Lowering) (root : String) (fs : Formals) (policy : Policy) : Prop where
  graph : Shared l.graph root fs policy
  frames : ∀ w ∈ l.workerFrames, w.proc.decl.nativeLeaf.isNone → Assigned l.graph fs policy w.toProcedure

theorem prepared (ran : Lowering.prepare src root names observe_ fresh boundary layout inputs opts options separate imports abi = .ok l)
    (unique : Unique l.graph) :
    ∃ policy, Lowered l root (formals l.graph root options {lookup := imports,isCallback := abi.isCallback}) policy := by
  obtain ⟨pr,done,eq,_,members⟩ := Native.Bounds.prepared_workers ran
  obtain ⟨p,law,assign⟩ := planned done (eq ▸ unique)
  refine ⟨p,?_⟩
  constructor <;> rw [eq]
  · exact law
  · exact fun w mem live => assign _ (members w mem) live

theorem Lowered.worker {w : WorkerPlan} (h : Lowered l root fs policy) (chosen : w ∈ (l.planWorkers reader_ kernels).workers)
    (live : w.proc.decl.nativeLeaf.isNone) : Assigned l.graph fs policy (variantFrame variant w.toEmitter).toProcedure := by
  obtain ⟨f,mem,eq⟩ := Vive.Compiler.Optimization.WordDecisions.selected (variant := variant) chosen
  have same : (variantFrame variant w.toEmitter).toProcedure.proc.decl.nativeLeaf.isNone := live
  rw [eq] at same ⊢
  exact h.frames f mem same

def Policy.read (policy : Policy) (fs : Formals) (p : CheckedProc) (pc : Nat) :=
  Worklist.demandAt (contextOf p (fs p.decl.name)) (policy.demand fs p) pc

theorem Assigned.choice (h : Assigned g fs policy w) : Chosen width (policy.read fs w.proc pc) (w.bitDemand.read pc width) := by
  rw [h.2,Policy.output,Worklist.observation]
  split
  · exact (Worklist.projected _ _ _).read _ _
  · left; simp [Vive.Core.BitDemand.Plan.read]

open Renderer
open Renderer.ByteAccess.Demand (ReadsDemand)
open Renderer.Statement (plain)
open Reference (readByteView readArg)

/-- The demanded bits in the chosen worker's actual C load are
the ones belonging to the graph-wide policy. -/
theorem Lowered.load {w : WorkerPlan} (shared : Lowered l root fs policy)
    (member_ : w ∈ (l.planWorkers reader_ kernels).workers) (ordinary : w.proc.decl.nativeLeaf.isNone)
    (reach : ByteAccess.Justified w.toProcedure pc body s)
    (made : Native.Instructions.emitOp (variantFrame variant w.toEmitter) plans pc (.byteLoad dst src idx width) yes no body none fp win = .ok stmt)
    (len : input.length.toNat = view.length) (base : readByteView s src = .ok view)
    (backed : CopyBytes.Backed m view) (position : readArg s idx = .ok input.pos) :
    let e := variantFrame variant w.toEmitter
    ReadsDemand (policy.read fs w.proc pc) e dst src (ByteAccess.index e pc (.byteLoad dst src idx width) idx body none)
      width yes no (plain uses stmt) exec s m view input :=
  ByteAccess.Demand.justified reach made (shared.worker (variant := variant) member_ ordinary).choice len base backed position

end ViveProofs.Optimization.BitDemand.Calls
