-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Bounds
import Vive.Core.Native.BoundsProof
import Vive.Core.StoredWordBounds

/-! Static guard omissions justified by the actual prepared worker
    and a reachable state of the selected graph. -/
namespace ViveProofs.Renderer.ByteAccess
open Vive.Core

open Reference Native Optimizer

/-- Facts needed by the ordinary instruction emitter. Guarded loop
    transformations with their own cursors use distinct evidence. -/
structure Justified (q : Procedure) (pc : Nat) (body : Body) (slots : Slots) : Prop where
  within : ∀ {op a i n}, (GuardedAccess.resolve q pc op body none).1 = .proved → Access.ofOp op = some a →
    readArg slots a.index = .ok i → Elision.Storage slots a.owner a.kind n → i.toNat + a.width ≤ n
  fits : ∀ {arg l value}, q.storedWords.admits pc arg l → readArg slots arg = .ok value → value ≤ l.maxValue

theorem inspected
    (ran : Lowering.prepare graph rootName names observe fresh boundary alloc inputs policy opts separate imports abi = .ok l)
    (tables : (Bounds.inspect l).sourceTables)
    (chosen : w ∈ (l.planWorkers table kernels).workers)
    (root_ : l.graph.procs.find? (·.decl.name == rootName) = some root)
    (arity : args.size = root.decl.args.length) (path : Reachable l.graph exec root args initial w.proc pc s)
    (guarded : body ≠ .ordinary → ∃ start, History l.graph exec w.proc start pc s ∧ Elision.dispatched w.toWorker start body) :
    Justified w.toProcedure pc body s := by
  exact ⟨fun omission op read bytes => Bounds.inspected_bound ran tables chosen omission op root_ arity path guarded read bytes,
    fun used read => w.storedWords.value_fits path used read⟩

theorem closed
    (ran : Lowering.prepare graph rootName names observe fresh boundary alloc inputs policy opts separate imports abi = .ok l)
    (source : ReturnBounds.ClosedSource l.graph)
    (chosen : w ∈ (l.planWorkers table kernels).workers)
    (root_ : l.graph.procs.find? (·.decl.name == rootName) = some root)
    (arity : args.size = root.decl.args.length) (calls : incomingArity l.graph w.proc)
    (path : Reachable l.graph exec root args initial w.proc pc s) :
    Justified w.toProcedure pc .ordinary s := by
  exact ⟨fun omission op read bytes => Bounds.ordinary_bound ran source chosen omission op root_ arity calls path read bytes,
    fun used read => w.storedWords.value_fits path used read⟩

private theorem source (h : readByteView slots src = .ok view) :
    Elision.Storage slots src .bytes view.length := by
  obtain ⟨v,live,ok⟩ := Result.bind_ok h
  cases v <;> try contradiction
  cases Except.ok.inj ok
  exact .bytes live

private theorem proof_used {q : Procedure} (used : granted input (GuardedAccess.resolve q pc op body none).1) :
    (GuardedAccess.resolve q pc op body none).1 = .proved := by
  unfold GuardedAccess.resolve at *
  cases ver : Elision.sameAddress q.proc pc op <;> cases h : q.inBounds pc body <;>
    simp [ver,h,AccessBounds.of,granted] at *

theorem Justified.guard (h : Justified q pc body s)
    (site : Access.ofOp op = some ⟨.bytes,slot,idx,l.bytes⟩)
    (len : input.length.toNat = view.length) (base : readByteView s slot = .ok view)
    (position : readArg s idx = .ok input.pos) :
    BoundsOK input (GuardedAccess.resolve q pc op body none).1 l := by
  intro granted
  rw [Room,len]
  exact h.within (proof_used granted) site position (source base)

theorem Justified.size (h : Justified q pc body s) (word : readArg s val = .ok input.value) :
    FitsOK input (q.storedWords.admits pc val l) l :=
  fun used => h.fits used word

end ViveProofs.Renderer.ByteAccess
