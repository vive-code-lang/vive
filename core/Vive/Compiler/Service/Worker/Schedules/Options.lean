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
open C.Service (Wrapper Response)
open C.Service.Body (Definitions Effect)
open C.Service.Body.Scheduling (Profile Granularity Starts examine Goal State Node Frontier layer breadth unique search cost bootAt)

private def questionsAt (node : Node) := node.turns.flatMap Worker.questions

def questions (work : List Node) := work.flatMap questionsAt

private theorem same_inspection (ready : Ready scope (questionsAt node)) (ok : scope.has cfg) :
    node.inspect cfg want = node.inspect scope.value want := by
  have events : node.turns.map (Effect.run cfg) = node.turns.map (Effect.run scope.value) := by
    apply List.map_congr_left
    intro e picked
    exact Worker.same e scope (fun k hit => ready k (List.mem_flatMap.mpr ⟨e,picked,hit⟩)) ok
  simp only [Node.inspect,Node.expand,events]

theorem same_layer (ready : Ready scope (questions work)) (ok : scope.has cfg) :
    layer cfg want work = layer scope.value want work := by
  induction work with
  | nil => rfl
  | cons node rest ih =>
    have first : Ready scope (questionsAt node) := fun k h => ready k (List.mem_append_left _ h)
    have tail : Ready scope (questions rest) := fun k h => ready k (List.mem_append_right _ h)
    simp only [layer,same_inspection first ok,ih tail]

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

/-- A weaker goal accepts every successful layer. At a rejected
    layer, retain the incoming frontier. -/
private def loop (how : Starts) (defs : Definitions) (probe : Goal)
    (finish : ∀ part, Refines part domain → Checkpoint how defs f probe part → Build part goal)
    (spent : Nat) (states : List State) (fuel : Nat) (scope : Domain) (sub : Refines scope domain)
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
      match shift : layer part.value probe work with
      | none => finish part smaller' ⟨⟨spent,s::rest,n+1⟩,none,fun cfg ok => by
          simp only [valid cfg (smaller cfg ok) probe (Goal.Relaxes.refl probe),Cursor.run,search]
          rw [same_layer ready ok,shift]
          rfl, fun cfg ok => valid cfg (smaller cfg ok)⟩
      | some ys =>
        match Frontier.build (s::rest) ys with
        | .persistent repeated =>
          have exhausted : Prefix how defs f probe part ⟨spent,s::rest,0⟩ := fun cfg ok want accepts => by
            have same := (same_layer (want := want) ready ok).trans (accepts.layer shift)
            rw [valid cfg (smaller cfg ok) want accepts,Cursor.run,C.Service.Body.Scheduling.persistent same repeated]
            rfl
          finish part smaller' ⟨⟨spent,s::rest,0⟩,none,fun cfg ok => exhausted cfg ok probe (.refl probe),exhausted⟩
        | .next next exact_ =>
          loop how defs probe finish (spent+breadth (s::rest)) next n part smaller'
            (fun cfg ok want accepts => by
              simp only [exact_,valid cfg (smaller cfg ok) want accepts,Cursor.run,search]
              rw [same_layer ready ok,accepts.layer shift]
              cases out : search defs cfg how want n (unique ys) <;> simp [out,Nat.add_assoc])

def examineWith (how : Starts) (defs : Definitions) (main : C.Service.Wrapper) (want : Goal) (fuel : Nat) (g : Granularity)
    (scope : Domain) (finish : Continue scope (fun cfg => examine defs cfg main want fuel g how) goal) : Build scope goal :=
  match start : defs.start main.input with
  | none => finish scope none (fun _ x => x) (by intro cfg _; simp [examine,start])
  | some a => loop (f := fun want cfg => examine defs cfg main want fuel g how) how defs want
      (fun part sub seen => finish part seen.budget sub seen.fixed)
      0 [bootAt g a] fuel scope (fun _ x => x)
      (by intro cfg _ _ _; simp [Cursor.run,examine,start])

def examineAt (defs : Definitions) (main : C.Service.Wrapper) (want : Goal) (fuel : Nat) (g : Granularity)
    (scope : Domain) (finish : Continue scope (fun cfg => examine defs cfg main want fuel g) goal) : Build scope goal :=
  examineWith true defs main want fuel g scope finish

/-- Continue a partially searched native schedule once its expected
    observation is known in a refined launch domain. -/
abbrev Resume (how : Starts) (defs : Definitions) (main : Wrapper) (fuel : Nat)
    (profile : Profile) (scope : Domain) (goal : RunOptions → α) :=
  ∀ part, Refines part scope → ∀ out : Option Response,
    Continue part (fun cfg => cost defs cfg main out fuel profile how) goal → Build part goal

private def prefixGoal (how : Starts) (defs : Definitions) (profile : Profile) :=
  profile.observing defs (fun _ => false) how

private theorem accepts (profile : Profile) (how : Starts) :
    (profile.goal defs main out how).Relaxes (prefixGoal how defs profile) := by
  constructor
  · cases how <;> exact fun _ h => h
  · intro s done
    cases how
    · contradiction
    · simp [prefixGoal,Profile.observing] at done
      simp [Profile.goal,Profile.observing,done]

private def Checkpoint.resume {profile : Profile}
    (saved : Checkpoint how defs (fun want cfg => examine defs cfg main want fuel profile.granularity how)
      (prefixGoal how defs profile) scope) : Resume how defs main fuel profile scope goal :=
  fun part sub out finish =>
    let want := profile.goal defs main out how
    let pos := saved.cursor
    loop (f := pos.run how defs) how defs want (fun last smaller seen =>
      finish last seen.budget smaller (fun cfg ok =>
        (saved.reached cfg (sub cfg (smaller cfg ok)) want (accepts profile how)).trans (seen.fixed cfg ok)))
      pos.spent pos.states pos.fuel part (fun _ x => x) (by intro cfg _ _ _; rfl)

/-- Search the shared native prefix before any source option partitions
    the launch domain. Refused mandatory starts need no source response.
    Resume at the first layer where an ordinary quiet outcome matters. -/
def beforeResponse (how : Starts) (defs : Definitions) (main : Wrapper) (fuel : Nat)
    (profile : Profile) (scope : Domain) (done : ∀ part, Resume how defs main fuel profile part goal → Build part goal) :
    Build scope goal :=
  match start : defs.start main.input with
  | none => done scope (fun part _ _ finish => finish part none (fun _ x => x)
      (by intro cfg _; simp [cost,examine,start]))
  | some a =>
    loop (f := fun want cfg => examine defs cfg main want fuel profile.granularity how)
      how defs (prefixGoal how defs profile)
      (fun part _ seen => done part seen.resume)
      0 [bootAt profile.granularity a] fuel scope (fun _ x => x)
      (by intro cfg _ _ _; simp [Cursor.run,examine,start])

end Vive.Compiler.Service.Worker.Schedules
