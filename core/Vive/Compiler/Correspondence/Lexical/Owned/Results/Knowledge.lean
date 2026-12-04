-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Program
import Vive.Compiler.Correspondence.Lexical.Owned.Results.History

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

structure Knowledge where
  count : Nat
  assumptions : Profile Atom
  tests : Marked.Facts

def Knowledge.proves (k : Knowledge) (owner : Nominal) (env : Tape) :=
  Satisfies k.assumptions owner env ∧ Marked.Holds env k.tests

def Evidence (k : Knowledge) (owner : Nominal) (env : Tape) :=
  env.calls.length = k.count ∧ ∀ future, k.proves owner (extend env future)

theorem Evidence.now (h : Evidence k owner env) : k.proves owner env := by simpa using h.2 []

def Knowledge.initial (input : Profile Place) : Knowledge := ⟨0,instantiate .input input,[]⟩

theorem initial (args : Agrees pre owner xs) : Evidence (Knowledge.initial pre) owner ⟨xs,[]⟩ := by
  refine ⟨rfl,fun future => ?_⟩
  exact ⟨(instantiate_iff (s := xs) (fun _ => rfl)).mpr args,by simp [Marked.Holds,Knowledge.initial]⟩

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
  ⟨k.count+1,instantiate (.reply k.count) post ++ k.assumptions,k.tests⟩

theorem Evidence.after {r : Exchange} (h : Evidence k owner env) (post : Agrees profile owner r.returned) :
    Evidence (k.after profile) owner (Exact.received env r) := by
  refine ⟨by simp [Exact.received,Knowledge.after,h.1],fun tail => ?_⟩
  rw [extend_after]
  obtain ⟨earlier,tests⟩ := h.2 (r :: tail)
  refine ⟨List.forall_mem_append.mpr ⟨?_,earlier⟩,tests⟩
  apply (instantiate_iff ?_).mpr post
  intro i
  simp [Atom.value,extend,←h.1]

def Entails (k : Knowledge) (xs : Nat → Atom) (profile : Profile Place) :=
  ∀ owner env, k.proves owner env → Satisfies (instantiate xs profile) owner env

theorem Entails.output (h : Entails k (lane packet) profile) (seen : Evidence k owner env) :
    Agrees profile owner (packet.values env) :=
  (instantiate_iff (lane_value packet env)).mp (h owner env seen.now)

theorem Entails.loop (h : Entails k (slot values) profile) (seen : Evidence k owner env) :
    Evidence (Knowledge.initial profile) owner ⟨Exact.capture env values,[]⟩ :=
  initial ((instantiate_iff (slot_value values)).mp (h owner env seen.now))

end Vive.Compiler.Correspondence.Lexical.Owned.Results
