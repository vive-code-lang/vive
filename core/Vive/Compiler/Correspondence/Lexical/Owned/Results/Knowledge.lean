-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Program
import Vive.Compiler.Correspondence.Lexical.Owned.Results.History
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Bounds

/-!
# Evidence carried through a lexical phase

The evidence consists of the original input profiles, earlier
reply profiles and the comparisons selected by the path. Extending
the tape preserves these facts. A recurrent phase starts with
its own captured arguments.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

def simple : Format Atom → Clause Atom | [r] => r | _ => []
def gather (pre : Profile Atom) := pre.flatMap simple
theorem gathered (h : Satisfies pre owner env) : Clause.holds (gather pre) owner (Atom.value env) := by
  intro f mem
  obtain ⟨fmt,hit,entry⟩ := List.mem_flatMap.mp mem
  obtain ⟨r,some_,evidence⟩ := h _ hit
  unfold simple at entry
  split at entry
  · simp only [List.mem_singleton] at some_
    cases some_
    exact evidence f entry
  · contradiction

structure Knowledge where
  count : Nat
  assumptions : Profile Atom
  tests : Marked.Facts
  facts : Clause Atom
  cached : facts = gather assumptions

def Knowledge.proves (k : Knowledge) (owner : Nominal) (env : Tape) :=
  Satisfies k.assumptions owner env ∧ Marked.Holds env k.tests

theorem Knowledge.read {k : Knowledge} (valid : k.proves owner env) : Clause.holds k.facts owner (Atom.value env) := by
  rw [k.cached]
  exact gathered valid.1

def Evidence (k : Knowledge) (owner : Nominal) (env : Tape) :=
  env.calls.length = k.count ∧ ∀ future, k.proves owner (extend env future)

theorem Evidence.now (h : Evidence k owner env) : k.proves owner env := by simpa using h.2 []

def Knowledge.initial (input : Profile Place) : Knowledge :=
  let profile := instantiate .input input
  let facts := gather profile
  ⟨0,profile,Learned facts,facts,rfl⟩

theorem initial (args : Agrees pre owner xs) : Evidence (Knowledge.initial pre) owner ⟨xs,[]⟩ := by
  refine ⟨rfl,fun future => ?_⟩
  have initial_ : Satisfies (instantiate .input pre) owner (extend ⟨xs,[]⟩ future) :=
    (instantiate_iff (s := xs) (fun _ => rfl)).mpr args
  exact ⟨initial_,Clause.known (gathered initial_)⟩

def Knowledge.test (k : Knowledge) (t : Test) (b : Bool) :=
  if ready k.count t then {k with tests := (t,b) :: k.tests} else k

theorem Evidence.test {t : Test} (h : Evidence k owner env) (result : t.value env = some b) : Evidence (k.test t b) owner env := by
  unfold Knowledge.test
  split
  · rename_i ok
    refine ⟨h.1,fun next => ⟨(h.2 next).1,(h.2 next).2.add ?_⟩⟩
    rw [←h.1] at ok
    exact (stable_test ok).trans result
  · exact h

def Knowledge.after (k : Knowledge) (post : Profile Place) : Knowledge :=
  let profile := instantiate (.reply k.count) post
  let facts := gather profile
  ⟨k.count+1,profile ++ k.assumptions,Learned facts ++ k.tests,facts ++ k.facts,by simp [facts,gather,k.cached]⟩

theorem Evidence.after {r : Exchange} (h : Evidence k owner env) (post : Agrees profile owner r.returned) :
    Evidence (k.after profile) owner (Exact.received env r) := by
  refine ⟨by simp [Exact.received,Knowledge.after,h.1],fun tail => ?_⟩
  rw [extend_after]
  obtain ⟨earlier,tests⟩ := h.2 (r :: tail)
  have new_ : Satisfies (instantiate (.reply k.count) profile) owner (extend env (r :: tail)) := by
    apply (instantiate_iff ?_).mpr post
    intro i
    simp [Atom.value,extend,←h.1]
  exact ⟨List.forall_mem_append.mpr ⟨new_,earlier⟩,List.forall_mem_append.mpr ⟨Clause.known (gathered new_),tests⟩⟩

def Entails (k : Knowledge) (xs : Nat → Atom) (profile : Profile Place) :=
  ∀ owner env, k.proves owner env → Satisfies (instantiate xs profile) owner env

theorem Entails.output (h : Entails k (lane packet) profile) (seen : Evidence k owner env) :
    Agrees profile owner (packet.values env) :=
  (instantiate_iff (lane_value packet env)).mp (h owner env seen.now)

theorem Entails.loop (h : Entails k (slot values) profile) (seen : Evidence k owner env) :
    Evidence (Knowledge.initial profile) owner ⟨Exact.capture env values,[]⟩ :=
  initial ((instantiate_iff (slot_value values)).mp (h owner env seen.now))

end Vive.Compiler.Correspondence.Lexical.Owned.Results
