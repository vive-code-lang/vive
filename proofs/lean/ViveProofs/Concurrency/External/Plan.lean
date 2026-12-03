-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Inspect
import ViveProofs.Concurrency.External.State
import Vive.Core.Reference.Interleaving.Authority.Check
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Check
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Check

/-! Initialize the boundary from a checked graph. For destination
    arenas, host transfers account for the assets carried across
    the provider interface, and entry tickets must be available. -/
namespace ViveProofs.Concurrency.External
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

open Ownership (Asset)
open Runnable (boot)
open Ownership.Arena (pending)
open FrameOccupancy.Composition (Inputs)

inductive Method where
  | regular
  | linear
  | reserved
  deriving DecidableEq, Repr

abbrev Credit := Asset → Nat

def Conserved (r : Request) (before : Credit) (reply : Answer) (after : Credit) :=
  match reply with
  | none => before = after
  | some out => ∀ asset, before asset + asset.frame r.values = after asset + asset.frame out.slots

def session (p : Checked) (names : List String) (method : Method) (cfg : RunOptions) (policy : RunPolicy) (allow : Admission)
    (bond : σ → Credit) : Session σ :=
  ⟨p,names,cfg,policy,allow,fun r host val after =>
    r.valid p val ∧ (method ≠ .regular → Conserved r (bond host) val (bond after))⟩

def Needs (method : Method) (p : Checked) (q : CheckedProc) (args : Slots) (m : Memory) (credit : Credit) :=
  Inputs p.records q.decl args ∧
    match method with
    | .regular => True
    | .linear => Ownership.Arena.Linear.Closed m ∧ Asset.capacity.frame args + credit .capacity ≤ m.held
    | .reserved => ∃ tags, Ownership.Arena.Scoped.Available tags q.decl args m ∧ Ownership.Arena.Valid p.records tags m ∧
        Asset.capacity.frame args + credit .capacity + pending .capacity m ≤ m.held

variable {σ : Type} {p : Checked} {bond : σ → Credit}

private theorem silent : Silent (session p names method cfg policy allow bond) :=
  fun _ _ => ⟨(fun _ h => by cases h),fun _ => rfl⟩

private theorem declared : Hosted.Respondent p names (player (session p names method cfg policy allow bond)) :=
  answers silent (fun _ _ _ _ h => h.1)

private theorem accounts (aux : method ≠ Method.regular) :
    Hosted.Accounted (player (session p names method cfg policy allow bond)) p (fun s => bond s.1) := by
  constructor
  · intro _ _ _ _ _ wait
    exact (permitted silent wait).2 aux
  · intro _ _ _ _ _ _ got
    exact (permitted silent got.reply).2 aux

private theorem receives : Runnable.Accepts p names (player (session p names method cfg policy allow bond)) :=
  accepts (session p names method cfg policy allow bond)

def initial (q : CheckedProc) (args : Slots) (m : Memory) (host : σ) :=
  let (t,w) := boot q args m
  (t,(w,host))

/-- Identify the frame and ownership evidence used at startup. -/
inductive Family (src : Program) (p : Checked) (name : String) : CheckedProc → List String → Method → Prop where
  | ordinary (scope : Hosted.Unwind src p name) (run : Runnable.Certificate src p scope.proc scope.frame.names) :
      Family src p name scope.proc scope.frame.names .regular
  | linear (scope : Ownership.Arena.Certificate src p name) (law : Ownership.Arena.Linear.Certificate scope)
      (run : Runnable.Certificate src p scope.root scope.names) :
      Family src p name scope.root scope.names .linear
  | reserved (scope : Ownership.Arena.Certificate src p name) (law : Ownership.Arena.Scoped.Certificate scope)
      (run : Runnable.Certificate src p scope.root scope.names) :
      Family src p name scope.root scope.names .reserved

structure Plan (p : Checked) (name : String) (src : Program := Vive.Compiler.Inspect.declarations p) where
  root : CheckedProc
  resolved : p.findProc? name = some root
  names : List String
  method : Method
  family : Family src p name root names method

def Plan.environment (plan : Plan p name src) (cfg : RunOptions) (policy : RunPolicy)
    (allow : Admission) (bond : σ → Credit) :=
  session p plan.names plan.method cfg policy allow bond

theorem Plan.starts (plan : Plan p name src) (bond : σ → Credit) (host : σ) (args : Slots) (mem : Memory)
    (needs : Needs plan.method p plan.root args mem (bond host)) (cfg policy allow) :
    Valid (session p plan.names plan.method cfg policy allow bond)
      (initial plan.root args mem host).1 (initial plan.root args mem host).2 := by
  intro _
  obtain ⟨_,_,_,_,ev⟩ := plan
  cases ev with
  | ordinary scope run =>
    exact Runnable.unwind scope run needs.1 declared receives
  | linear scope law run =>
    exact Runnable.linear scope law run needs.1 declared receives needs.2.1 (accounts (method := .linear) (by decide)) needs.2.2
  | reserved scope law run =>
    obtain ⟨typed,_,available,store,funds⟩ := needs
    exact Runnable.scoped scope law run typed declared receives available store (accounts (method := .reserved) (by decide)) funds

private def ordinary? (src : Program) (p : Checked) (name : String) (auth : Authority.Plan p) : Result (Plan p name src) := do
  let frame ← (FrameOccupancy.Composition.certifySupplied src p name).mapError reprStr
  let scope ← (Hosted.unwind frame).mapError reprStr
  let run ← (Runnable.certify src p name scope.proc scope.frame.names scope.resolved auth).mapError reprStr
  return ⟨_,scope.resolved,_,_,.ordinary scope run⟩

def certify (src : Program) (p : Checked) (name : String) : Result (Plan p name src) := do
  let auth ← (Authority.certify p).mapError reprStr
  if let .ok regular := ordinary? src p name auth then return regular
  let arena ← Ownership.Arena.certify src p name
  let run ← (Runnable.certify src p name arena.root arena.names arena.resolved auth).mapError reprStr
  if let .ok law := Ownership.Arena.Linear.certify arena then return ⟨_,arena.resolved,_,_,.linear arena law run⟩
  let law ← Ownership.Arena.Scoped.certify arena
  return ⟨_,arena.resolved,_,_,.reserved arena law run⟩

end ViveProofs.Concurrency.External
