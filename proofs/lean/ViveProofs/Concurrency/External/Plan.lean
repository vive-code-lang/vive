-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

structure Plan (p : Checked) (name : String) where
  root : CheckedProc
  resolved : p.findProc? name = some root
  names : List String
  method : Method
  starts : ∀ {σ : Type} (bond : σ → Credit) (host : σ) (args : Slots) (mem : Memory),
    Needs method p root args mem (bond host) → ∀ cfg policy allow,
    Valid (session p names method cfg policy allow bond) (initial root args mem host).1 (initial root args mem host).2

private def ordinary (scope : Hosted.Unwind src p name) (run : Runnable.Certificate src p scope.proc scope.frame.names) : Plan p name where
  root := scope.proc
  resolved := scope.resolved
  names := scope.frame.names
  method := .regular
  starts := by
    intro _ _ _ _ _ needs _ _ _ _
    exact Runnable.unwind scope run needs.1 declared receives

private def linear (scope : Ownership.Arena.Certificate src p name) (law : Ownership.Arena.Linear.Certificate scope)
    (run : Runnable.Certificate src p scope.root scope.names) : Plan p name where
  root := scope.root
  resolved := scope.resolved
  names := scope.names
  method := .linear
  starts := by
    intro _ _ _ _ _ needs _ _ _ _
    exact Runnable.linear scope law run needs.1 declared receives needs.2.1 (accounts (by decide)) needs.2.2

private def reserved (scope : Ownership.Arena.Certificate src p name) (law : Ownership.Arena.Scoped.Certificate scope)
    (run : Runnable.Certificate src p scope.root scope.names) : Plan p name where
  root := scope.root
  resolved := scope.resolved
  names := scope.names
  method := .reserved
  starts := by
    intro _ _ _ _ _ needs _ _ _ _
    obtain ⟨typed,_,available,store,funds⟩ := needs
    exact Runnable.scoped scope law run typed declared receives available store (accounts (by decide)) funds

private def ordinary? (src : Program) (p : Checked) (name : String) (auth : Authority.Plan p) : Result (Plan p name) := do
  let frame ← (FrameOccupancy.Composition.certifySupplied src p name).mapError reprStr
  let scope ← (Hosted.unwind frame).mapError reprStr
  let run ← (Runnable.certify src p name scope.proc scope.frame.names scope.resolved auth).mapError reprStr
  return ordinary scope run

def certify (src : Program) (p : Checked) (name : String) : Result (Plan p name) := do
  let auth ← (Authority.certify p).mapError reprStr
  if let .ok regular := ordinary? src p name auth then return regular
  let arena ← Ownership.Arena.certify src p name
  let run ← (Runnable.certify src p name arena.root arena.names arena.resolved auth).mapError reprStr
  if let .ok law := Ownership.Arena.Linear.certify arena then return linear arena law run
  return reserved arena (← Ownership.Arena.Scoped.certify arena) run

end ViveProofs.Concurrency.External
