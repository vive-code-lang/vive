-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Reduction

/-! Field and Result projection use the receiver's known component
    and the expected type supplied by their surrounding expression.
    An unresolved receiver keeps the latter constraint and schedules
    another scan when its source slot becomes known. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

open Watching (typeAt live PendingAt)

inductive Projection where
  | field (member : Token)
  | success (site : Token)

def Projection.read (p : Projection) (expr : Expr) :=
  match p with
  | .field t => expr.field t
  | .success s => .propagate s expr

def Projection.select (p : Projection) (env : TypeEnv) : Ty → Option Ty :=
  match p with
  | .field t => (fieldType env · t.text)
  | .success _ => successType

def Ordinary (expr : Expr) := ∀ group body, expr ≠ .spawn group body

theorem probe_projection (p : Projection) (h : Ordinary e) (expected : Option Var) (defer : Bool) (q : Snapshot old) :
    probe (p.read e) expected defer q =
      let base := probe e none false q
      project base.1 (p.select base.2.types) expected base.2 := by
  cases p with
  | field t => rw [Projection.read,probe.eq_6]; rfl
  | success t => rw [Projection.read,probe.eq_11 _ _ _ _ h]; rfl

theorem probe_local (p : Projection) {q : Snapshot old} (hit : q.locals[x.text]? = some v) :
    probe (p.read (.name x)) expected defer q = project v (p.select q.types) expected q := by
  rw [probe_projection p (by simp [Ordinary]),probe_name hit]
  rfl

def Projected (anchor : Option Ty) (expected : Option Var) (σ : Assignment) (ty : Ty) :=
  FromAnchor anchor ty ∧ Matches expected σ ty

private theorem remaining {q : Snapshot old} (bound : bounded q) (slot : Allocated (width q) expected) :
    Reads (observe v q).2 (project v select expected q) (Projected ((typeAt q.forest v).bind select) expected) := by
  have seen := (observe_keeps bound v).1.grows
  have fresh := allocate_reads seen.bounded ((observe v q).1.bind select)
  have out := fresh.attach (slot.grow seen.size)
  rw [←Watching.observed q v]
  exact out

theorem project_reads {q : Snapshot old} (bound : bounded q) (slot : Allocated (width q) expected) :
    Reads q (project v select expected q) (Projected ((typeAt q.forest v).bind select) expected) := by
  obtain ⟨first,kept⟩ := observe_keeps bound v
  let r := Projected ((typeAt q.forest v).bind select) expected
  have next : Reads (observe v q).2 (project v select expected q) r := remaining bound slot
  refine ⟨?_,next.allocated,next.locals.trans kept⟩
  have both := Transfer.then (after := fun σ (_ : Unit) => r σ) first next.toTransfer (by
    intro σ τ agree
    funext _ ty
    exact congrArg (fun f => FromAnchor ((typeAt q.forest v).bind select) ty ∧ f ty) (slot.stable σ τ agree))
  exact both.congr (by simp [r])

theorem project_pending {q : Snapshot old} (bound : bounded q) (slot : Allocated (width q) expected)
    (ready : Watching.Ready n q.forest q.pending.queue) (extent : n ≤ width q) (original : j < n)
    (missing : typeAt q.forest v = none) (alias : live q.forest v = live q.forest j) :
    let z := (project v select expected q).2
    PendingAt z.forest z.pending.queue j q.pending.queue.current := by
  have initial := (observe_keeps bound v).1.grows
  have last := (remaining (v := v) (select := select) bound slot).grows.tracking
  exact last.pending (initial.tracking.flags ready.flags) (Nat.lt_of_lt_of_le original (Nat.le_trans extent initial.size))
    (.inr (Watching.waits ready.rooted original missing alias))

theorem Reads.context (read : Reads q out (fun σ x => σ i = x)) (t : Ty) :
    typeAt out.2.forest out.1 = some t ↔ typeAt q.forest i = some t := by
  rw [Watching.type_iff,Watching.type_iff]
  constructor
  · intro known_ σ fit
    obtain ⟨τ,model,_,eq⟩ := read.complete σ _ fit rfl
    exact eq.symm.trans (known_ τ model)
  · intro known_ τ fit
    let σ := q.forest.resolve (fun _ => t)
    have sol : Possible q (fun σ x => σ i = x) := ⟨σ,_,resolve_fits ..,rfl⟩
    exact (read.sound sol τ fit).symm.trans (known_ τ (read.grows.retains τ fit))

/-- While the receiver is unresolved, the types forced for the
    projection result are exactly those forced by its context. -/
theorem deferred_context {q : Snapshot old} (p : Projection) (name : q.locals[x.text]? = some v)
    (bound : bounded q) (slot : i < width q) (missing : typeAt q.forest v = none) :
    let out := probe (p.read (.name x)) (some i) defer q
    typeAt out.2.forest out.1 = some t ↔ typeAt q.forest i = some t := by
  rw [probe_local p name]
  apply Reads.context
  have allowed : Allocated (width q) (some i) := by simpa [Allocated] using slot
  exact (project_reads (v := v) (select := p.select q.types) bound allowed).congr (by
    simp [Projected,missing,FromAnchor,Matches])

end ViveProofs.Inference.Discovery
