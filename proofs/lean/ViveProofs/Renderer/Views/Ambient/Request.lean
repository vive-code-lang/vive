-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Ambient.Routing
import ViveProofs.Renderer.Views.Foreign.Request

/-! The actual worker passes the caller's cells to the parsed
    numerical handler only after its window preflight succeeds.
    The data-provider case keeps the existing borrowed dispatcher. -/
namespace ViveProofs.Renderer.Views.Ambient
open Vive Core Core.Reference Native.ViewC.Ambient
open Native.ViewC.Foreign (Catalog)
open C.Views.Ambient (effect numerical provider parameters cells values Services)
open Group (Current Stack Related)
variable {p : Checked} {root symbol : String} {u : C.TranslationUnit} {reg : Catalog}
variable {rule : Native.ViewC.Group.ExternalRule p u.definitions} {im : Native.ViewC.Group.Image p root symbol u .entire rule}
variable {notes : Core.Typing.Notes} {policy : RunPolicy} {scope : Interleaving.Addresses}
  {m before : Memory} {f : Native.ViewC.Group.Member p u.definitions} {start s : Slots}
  {pc : Nat} {c : C.Views.Slots} {loc : String} {ks : List Machine.Continuation} {ls : List C.Views.Program.Saved}
variable (typed : Core.Typing.WellTyped p root notes)
variable (cur : Current im notes policy scope m f start pc s c loc)
  (stack : Stack im notes policy scope m f start ks ls) (bounds : Interleaving.Confined scope before m)

variable {q : CheckedProc} {xs : List Nat} {ws : List CallWindow} {y z : Nat}
  (b : Binding f loc q xs ws y z)
  (site : f.proc.code[pc]? = some (.step (.call q.decl.name [] xs ws) y z))

abbrev passed (s : Slots) := Native.Transfers.enter s b.plan.plan

variable {parents : List (Nat × ByteView)} (opened : prepareCall s xs ws = .ok (some (passed b s,parents)))
abbrev Src (p : Checked) (policy : RunPolicy) (reg : Catalog) (env : Services σ)
    (f : Machine.Frame) (ks : List Machine.Continuation) (m : Memory) (st : σ) :=
  Provider.Step p policy (serve reg env) f ks m st

abbrev resumeAt (r : C.Scalar.Store) (ok : Bool) (c : C.Views.Slots) (m : Memory) (ls : List C.Views.Program.Saved) :=
  C.Views.Ambient.restore b.adapter.leaf.handler b.site b.plan.routes f.worker ⟨loc,c,m.regions⟩ ls ok r

theorem requested (allow : b.site.rejected (C.Views.lookup f.worker.vars c) = some false)
    (gathered : C.Views.Call.gather f.worker.vars c m.regions b.plan.routes = some vals) :
    effect u.definitions f.worker ⟨loc,c,m.regions⟩ ls =
      .query ⟨b.site.symbol,.numeric b.adapter.leaf.handler (cells b.adapter.leaf.handler vals),
        C.Views.Ambient.continuation b.adapter.leaf.handler b.site b.plan.routes f.worker ⟨loc,c,m.regions⟩ ls⟩ := by
  have place : b.site.routes f.worker.vars (parameters b.adapter.leaf.handler) = some b.plan.routes := b.plan.placed
  simp [effect,numerical,C.Views.Foreign.pending,b.found,b.unresolved,allow,guard,b.adapter.leaf.resolved,
    C.Views.Ambient.enter,place,gathered]

theorem ordinary {w : C.Views.Worker} {x : C.Views.Frame}
    (valid : C.Views.Program.advance (C.Views.Program.resolve texts) w x ls ≠ .undefined) :
    effect texts w x ls = .pure (C.Views.Program.advance (C.Views.Program.resolve texts) w x ls) := by
  cases h : C.Views.Foreign.pending texts w x with
  | none => simp [effect,numerical,h,provider,C.Views.Foreign.effect]
  | some _ => exact (valid (Foreign.missing h)).elim

theorem delegated (d : Native.ViewC.Foreign.Binding reg ds f loc q xs ws y z)
    (absent : C.Floating.Ambient.resolve u.definitions d.site.symbol = none) :
    effect u.definitions f.worker ⟨loc,c,m.regions⟩ ls = provider (C.Views.Foreign.effect u.definitions f.worker ⟨loc,c,m.regions⟩ ls) := by
  by_cases ok : d.site.rejected (C.Views.lookup f.worker.vars c) = some false
  all_goals simp [effect,numerical,C.Views.Foreign.pending,d.found,d.unresolved,ok,absent,guard] <;> rfl

open C.Scalar.Foreign (Step BlockEffect)
variable (env : Services σ)

theorem data_step {act : C.Views.Foreign.Effect} :
    Step env.host (provider act) st target final ↔ Step env.external act st target final := by
  constructor
  · intro r
    cases act with
    | pure x =>
      cases r with
      | pure eq => cases BlockEffect.pure.inj eq; exact .pure rfl
      | query req _ => cases req
    | query q =>
      cases r with
      | pure bad => cases bad
      | @query _ reply _ req h =>
        cases BlockEffect.query.inj req
        cases reply with
        | external v => exact .query rfl h
        | numeric _ _ => contradiction
  · intro r
    cases r with
    | pure eq => rw [eq]; exact .pure rfl
    | @query q a _ req h => rw [req]; exact .query (r := C.Views.Ambient.Output.external a) rfl h

include site opened in
theorem source_step :
    Src p policy reg env ⟨f.proc,pc,s⟩ ks m st next final ↔
      ∃ out, Reference.Ambient.serve env.numeric (.ambient b.adapter.leaf.op) (passed b s) m st out final ∧
        next = Hosted.received f.proc s xs parents y z ks out :=
  Hosted.issued_step site b.adapter.selected b.adapter.native opened

end ViveProofs.Renderer.Views.Ambient
