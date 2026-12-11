-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Observation
import Vive.Compiler.Service.Worker.Trace

/-!
# Covering launch options along every parsed C schedule

Each frontier node supplies its deferred turns to option discovery
and then to expansion in each resulting domain. The domain splits
only when an answer can vary. The accumulated selector periods
give the same budget as the concrete search in every configuration.
-/
namespace Vive.Compiler.Service.Worker.Schedules

open Launch
open Domain (Refines)
open Runtime.Service (RunOptions)
open C.Service (Wrapper)
open C.Service.Body (Definitions)
open C.Service.Body.Scheduling (Granularity Starts examine Goal State Node Frontier Reader Monitor layer layer_cons breadth unique search bootAt)

private def questionsAt (node : Node) := node.turns.flatMap (fun o => Worker.questions o.effect)

def questions (work : List Node) := work.flatMap questionsAt

private theorem same_inspection (ready : Ready scope (questionsAt node)) (ok : scope.has cfg) :
    node.inspect cfg want = node.inspect scope.value want := by
  have events : node.events cfg = node.events scope.value := by
    apply List.map_congr_left
    intro e picked
    exact Worker.same e.effect scope (fun k hit => ready k (List.mem_flatMap.mpr ⟨e,picked,hit⟩)) ok
  exact Node.inspect_events want events

theorem same_layer (ready : Ready scope (questions work)) (ok : scope.has cfg) :
    layer cfg want work = layer scope.value want work := by
  induction work with
  | nil => rfl
  | cons node rest ih =>
    have first : Ready scope (questionsAt node) := fun k h => ready k (List.mem_append_left _ h)
    have tail : Ready scope (questions rest) := fun k h => ready k (List.mem_append_right _ h)
    simp only [layer_cons,same_inspection first ok,ih tail]

def monitored (watch : Monitor) : Reader defs .either (watch.goal defs) :=
  ⟨watch.checks,watch.checks_eq⟩

def profiled (profile : C.Service.Body.Scheduling.Profile) (predicate : State → Bool) (how : Starts) :
    Reader defs how (profile.observing defs predicate how) :=
  ⟨profile.checks predicate how,profile.checks_eq predicate how⟩

private structure Cursor where
  spent : Nat
  states : List State
  fuel : Nat

private def Cursor.run (pos : Cursor) (how : Starts) (defs : Definitions) (want : Goal) (cfg : RunOptions) :=
  (search defs cfg how want pos.fuel pos.states).map (pos.spent + ·)

/-- For any goal that accepts the completed prefix, the cursor
    gives exactly the original search result and budget. -/
private def Prefix (how : Starts) (defs : Definitions) (f : Goal → RunOptions → Option Nat)
    (probe : Goal) (scope : Domain) (pos : Cursor) :=
  ∀ cfg, scope.has cfg → ∀ want : Goal, want.Relaxes probe → f want cfg = pos.run how defs want cfg

private structure Checkpoint (how : Starts) (defs : Definitions) (f : Goal → RunOptions → Option Nat)
    (probe : Goal) (scope : Domain) where
  cursor : Cursor
  budget : Option Nat
  fixed : Fixed scope (f probe) budget
  reached : Prefix how defs f probe scope cursor

/-- Brent's cycle search keeps one frontier for an interval that
    doubles each time it expires. A covered frontier refutes any
    finite bound, even if the productive steps have a longer period. -/
private structure Interval (how : Starts) (defs : Definitions) (scope : Domain) (states : List State) where
  origin : List State
  length : Nat
  remaining : Nat
  earlier : ∀ cfg, scope.has cfg → Frontier.From defs cfg how origin states

private def Interval.start (states : List State) (length := 1) : Interval how defs scope states :=
  ⟨states,length,length,fun _ _ => .refl states⟩

/-- A weaker goal accepts every successful layer. At a rejected
    layer, retain the incoming frontier. -/
private def loop (how : Starts) (defs : Definitions) (probe : Goal) (read : Reader defs how probe)
    (finish : ∀ part, Refines part domain → Checkpoint how defs f probe part → Build part goal)
    (spent : Nat) (states : List State) (fuel : Nat) (scope : Domain) (sub : Refines scope domain)
    (since : Interval how defs scope states)
    (valid : Prefix how defs f probe scope ⟨spent,states,fuel⟩) : Build scope goal :=
  match fuel,states with
  | remaining,[] => finish scope sub ⟨⟨spent,[],remaining⟩,some spent,fun cfg ok => by
      simpa [Cursor.run,search] using valid cfg ok probe (Goal.Relaxes.refl probe), valid⟩
  | 0,s::rest => finish scope sub ⟨⟨spent,s::rest,0⟩,none,fun cfg ok => by
      simpa [Cursor.run,search] using valid cfg ok probe (Goal.Relaxes.refl probe), valid⟩
  | n+1,s::rest =>
    let work := (s::rest).map (Node.ofState defs how)
    resolve scope (questions work) fun part smaller ready =>
      let smaller' := fun cfg ok => sub cfg (smaller cfg ok)
      have expanded := (read.agrees part.value (s::rest)).symm
      match got : read.check part.value work with
      | none => finish part smaller' ⟨⟨spent,s::rest,n+1⟩,none,fun cfg ok => by
          simp only [valid cfg (smaller cfg ok) probe (Goal.Relaxes.refl probe),Cursor.run,search]
          rw [same_layer ready ok,expanded.trans got]
          rfl, fun cfg ok => valid cfg (smaller cfg ok)⟩
      | some ys =>
        have shift : layer part.value probe work = some ys := expanded.trans got
        match Frontier.build (s::rest) since.origin ys with
        | .persistent repeated =>
          have exhausted : Prefix how defs f probe part ⟨spent,s::rest,0⟩ := fun cfg ok want accepts => by
            have same := (same_layer (want := want) ready ok).trans (accepts.layer shift)
            have unbounded : search defs cfg how want (n+1) (s::rest) = none := by
              cases repeated with
              | inl now => exact C.Service.Body.Scheduling.persistent (.refl _) same now
              | inr past => exact C.Service.Body.Scheduling.persistent (since.earlier cfg (smaller cfg ok)) same past
            rw [valid cfg (smaller cfg ok) want accepts,Cursor.run,unbounded]
            rfl
          finish part smaller' ⟨⟨spent,s::rest,0⟩,none,fun cfg ok => exhausted cfg ok probe (.refl probe),exhausted⟩
        | .next next exact_ =>
          let interval : Interval how defs part next :=
            if since.remaining == 1 then .start next (2*since.length)
            else ⟨since.origin,since.length,since.remaining-1,fun cfg ok => by
              rw [exact_]
              exact (since.earlier cfg (smaller cfg ok)).next ((same_layer ready ok).trans shift)⟩
          loop how defs probe read finish (spent+breadth (s::rest)) next n part smaller' interval
            (fun cfg ok want accepts => by
              simp only [exact_,valid cfg (smaller cfg ok) want accepts,Cursor.run,search]
              rw [same_layer ready ok,accepts.layer shift]
              cases out : search defs cfg how want n (unique ys) <;> simp [out,Nat.add_assoc])

def examineWith (how : Starts) (defs : Definitions) (main : Wrapper) (read : Reader defs how want)
    (fuel : Nat) (g : Granularity) (scope : Domain)
    (finish : Continue scope (fun cfg => examine defs cfg main want fuel g how) goal) : Build scope goal :=
  match start : defs.start main.input with
  | none => finish scope none (fun _ x => x) (by intro cfg _; simp [examine,start])
  | some a => loop (f := fun want cfg => examine defs cfg main want fuel g how) how defs want read
      (fun part sub seen => finish part seen.budget sub seen.fixed)
      0 [bootAt g a] fuel scope (fun _ x => x) (.start _)
      (by intro cfg _ _ _; simp [Cursor.run,examine,start])

/-- Any weaker goal resumes at the first layer the probe rejected.
    Option discovery can refine the launch domain before resuming. -/
abbrev Resume (how : Starts) (defs : Definitions) (main : Wrapper) (fuel : Nat)
    (g : Granularity) (probe : Goal) (scope : Domain) (goal : RunOptions → α) :=
  ∀ part, Refines part scope → ∀ {want : Goal}, Reader defs how want → want.Relaxes probe →
    Continue part (fun cfg => examine defs cfg main want fuel g how) goal → Build part goal

private def Checkpoint.resume
    (saved : Checkpoint how defs (fun want cfg => examine defs cfg main want fuel g how) probe scope) :
    Resume how defs main fuel g probe scope goal :=
  fun part sub {want} read accepts finish =>
    let pos := saved.cursor
    loop (f := pos.run how defs) how defs want read (fun last smaller seen =>
      finish last seen.budget smaller (fun cfg ok =>
        (saved.reached cfg (sub cfg (smaller cfg ok)) want accepts).trans (seen.fixed cfg ok)))
      pos.spent pos.states pos.fuel part (fun _ x => x) (.start _) (by intro cfg _ _ _; rfl)

/-- Search a shared prefix before determining each final observation. -/
def sharedPrefix (how : Starts) (defs : Definitions) (main : Wrapper) (fuel : Nat)
    (g : Granularity) (read : Reader defs how probe) (scope : Domain)
    (done : ∀ part, Resume how defs main fuel g probe part goal → Build part goal) : Build scope goal :=
  match start : defs.start main.input with
  | none => done scope (fun part _ {_} _ _ finish => finish part none (fun _ x => x)
      (by intro cfg _; simp [examine,start]))
  | some a =>
    loop (f := fun want cfg => examine defs cfg main want fuel g how)
      how defs probe read (fun part _ seen => done part seen.resume)
      0 [bootAt g a] fuel scope (fun _ x => x) (.start _)
      (by intro cfg _ _ _; simp [Cursor.run,examine,start])

end Vive.Compiler.Service.Worker.Schedules
