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
open C.Service.Body.Scheduling (Profile Granularity Starts examine Goal State Node layer breadth unique search cost bootAt)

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

private def loop (how : Starts) (defs : Definitions) (want : Goal) (finish : Continue domain f goal)
    (spent : Nat) (states : List State) (fuel : Nat) (scope : Domain) (sub : Refines scope domain)
    (valid : ∀ cfg, scope.has cfg → f cfg = (search defs cfg how want fuel states).map (spent + ·)) :
    Build scope goal :=
  match fuel,states with
  | _,[] => finish scope (some spent) sub (by simpa [Fixed,search] using valid)
  | 0,_::_ => finish scope none sub (by simpa [Fixed,search] using valid)
  | n+1,s::rest =>
    let work := (s::rest).map (Node.ofState defs how)
    resolve scope (questions work) fun part smaller ready =>
      let smaller' := fun cfg ok => sub cfg (smaller cfg ok)
      match shift : layer part.value want work with
      | none => finish part none smaller' (fun cfg ok => by
          simp only [valid cfg (smaller cfg ok),search]
          rw [same_layer ready ok,shift]
          rfl)
      | some ys => loop how defs want finish (spent+breadth (s::rest)) (unique ys) n part smaller'
          (fun cfg ok => by
            simp only [valid cfg (smaller cfg ok),search]
            rw [same_layer ready ok,shift]
            cases out : search defs cfg how want n (unique ys) <;> simp [out,Nat.add_assoc])

def examineWith (how : Starts) (defs : Definitions) (main : C.Service.Wrapper) (want : Goal) (fuel : Nat) (g : Granularity)
    (scope : Domain) (finish : Continue scope (fun cfg => examine defs cfg main want fuel g how) goal) : Build scope goal :=
  match start : defs.start main.input with
  | none => finish scope none (fun _ x => x) (by intro cfg _; simp [examine,start])
  | some a => loop how defs want finish 0 [bootAt g a] fuel scope (fun _ x => x)
      (by intro cfg _; simp [examine,start])

def examineAt (defs : Definitions) (main : C.Service.Wrapper) (want : Goal) (fuel : Nat) (g : Granularity)
    (scope : Domain) (finish : Continue scope (fun cfg => examine defs cfg main want fuel g) goal) : Build scope goal :=
  examineWith true defs main want fuel g scope finish

def costs (how : Starts) (defs : Definitions) (main : C.Service.Wrapper) (out : Option Response) (fuel : Nat)
    (profile : Profile) (scope : Domain) (finish : Continue scope (fun cfg => cost defs cfg main out fuel profile how) goal) : Build scope goal :=
  examineWith how defs main (profile.goal defs main out how) fuel profile.granularity scope finish

end Vive.Compiler.Service.Worker.Schedules
