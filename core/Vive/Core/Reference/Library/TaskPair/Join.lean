-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Pair

/-! After a join the release consumes the token returned
    by the right task, and the parent keeps the left
    token. A refused launch releases the original clone. -/
namespace Vive.Core.Reference.Library.TaskPair

open Dialogue (Env Method Cell Cells Target Script Replies itemAt)
open Dialogue.Scheduled (Summary Route Needs calls prior return_)
open TaskGroup (Atomic atomic?)
open TaskGroup.Scheduled (Mark observe quiet Publication)
open Interleaving.CallTree (Selection select?)
open Interleaving.Hosted (Driver)
open Cancellation (packed)
open TaskGroup.Lane (outcome)
open TaskGroup.Lane (arg)
open TaskGroup.Scheduled (signalled)
open Dialogue.Scheduled (call)
variable {q : CheckedProc} {d : Driver σ} {e : Env}
open TaskGroup.Scheduled (tokenClone tokenRelease)
variable {s : Pair p q} {id_ : UInt64}

variable {a b : Value}

def First (s : Env) (n : Nat) (id_ : UInt64) (a b : Value) := s.values n = input id_ a b
def Given (s : Env) (n : Nat) (id_ : UInt64) (ok : Bool) (v : Value) := Prefix (result id_ ok v) (s.values n)

theorem Given.key (h : Given e n id_ ok v) : some (arg e n 1) = packed id_ := by
  simp only [arg,Prefix.read h 1 (show 1<3 by decide)]
  rfl

theorem Given.item (h : Given e n id_ ok v) : arg e n 2 = outcome ok v := by
  simp only [arg,Prefix.read h 2 (show 2<3 by decide)]
  rfl

private theorem First.keep (h : First e n id_ a b) : e.slots (inputs n) = input id_ a b := by
  change #[some (arg e n 0),some (arg e n 1),some (arg e n 2),none,none] = _
  simp only [arg,show e.values n = _ from h]
  rfl

theorem First.children (h : First e 1 id_ a b) :
    e.slots (child 1) = attempt a id_ ∧ e.slots (child 2) = attempt b id_ := by
  change (#[some (arg e 1 1),some (arg e 1 0),none] = _) ∧ (#[some (arg e 1 2),some (arg e 1 0),none] = _)
  simp only [arg,show e.values 1 = _ from h]
  exact ⟨rfl,rfl⟩

theorem writes (h : Prefix (result id_ ok v) out) : layout_.holds args_ out := by
  intro i hi
  change i < 3 at hi
  rw [h.read i hi]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  all_goals first | rfl | exact ⟨_,rfl⟩

private theorem resultSlots (left : Given e 2 i t v) (right : Given e 1 j u w) :
    e.slots posts = output i (outcome t v) (outcome u w) := by
  change #[some (arg e 2 1),none,none,some (arg e 2 2),some (arg e 1 2)] = _
  rw [left.key,left.item,right.item]
  rfl

variable (s : Pair p q) (abi : Publication p d)
include abi

theorem Pair.declined (came : First e 1 id_ a b)
    (done_ : post [Mark.atomic (.released id_)] false (input id_ a b)) :
    Needs (calls observe d p policy) (retire s.b false) e post := by
  intro xs ok slots ran
  have token_ : e.slots #[itemAt 1 0] = #[packed id_] := by
    change #[some (arg e 1 0)] = _
    simp only [arg,show e.values 1 = _ from came]; rfl
  change calls _ _ _ _ _ (e.slots #[itemAt 1 0]) _ _ _ at ran
  rw [token_,call s.release.toMethod s.release.ordinary] at ran
  obtain ⟨rfl,held,rfl⟩ := tokenRelease abi s.release s.retired ran
  refine ⟨TaskGroup.Workers.releaseProfile held,?_⟩
  change post _ false ((e.bind slots e.mem).slots (inputs 2))
  rw [First.keep (e := e.bind slots e.mem) (n := 2) came]
  exact done_

theorem Pair.joined (left : Given e 1 i t v) (right : Given e 0 j u w)
    (done_ : post [Mark.atomic (.released j)] true (output i (outcome t v) (outcome u w))) :
    Needs (calls observe d p policy) (retire s.b true) e post := by
  intro xs ok slots ran
  have token_ : e.slots #[itemAt 0 1] = #[packed j] := congrArg (fun x => #[x]) right.key
  change calls _ _ _ _ _ (e.slots #[itemAt 0 1]) _ _ _ at ran
  rw [token_,call s.release.toMethod s.release.ordinary] at ran
  obtain ⟨rfl,held,rfl⟩ := tokenRelease abi s.release s.retired ran
  refine ⟨TaskGroup.Workers.releaseProfile held,?_⟩
  change post _ true ((e.bind slots e.mem).slots posts)
  rw [resultSlots (e := e.bind slots e.mem) left right]
  exact done_

end Vive.Core.Reference.Library.TaskPair
