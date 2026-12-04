-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Protocol
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Prove

/-!
# Checking profiles under alternative payloads

A completed direct response supplies one of its permitted rows.
Use unconditional constraints immediately. If the obligation
depends on a case of a prior payload, check it under every
possible row, using the existing tests to exclude other tags.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Results

open Core.Reference (Value Slots)
open Marked (Tape Atom Test Exchange Protocol Target Observation)
open Lexical (Domain)
open Exact (Signature Contracts)

def simple : Format Atom → Clause Atom | [r] => r | _ => []
def gather (pre : Profile Atom) := pre.flatMap simple
private def uses (t : Atom) (base : Atom) : Bool :=
  if t = base then true else
    match t with
    | .field x _ | .length x | .present x | .deref x | .reference x | .alternative _ x => uses x base
    | .binary _ x y | .element x y | .division _ x y | .consField x y => uses x base || uses y base
    | .window x y z => uses x base || uses y base || uses z base
    | _ => false

private def mentions (goals fields : Format Atom) :=
  goals.any fun row => row.any fun goal => fields.any fun options => options.any fun f => uses goal.term f.term

def choices (goal : Format Atom) (pre : Profile Atom) :=
  pre.filter fun rows => rows.length != 1 && mentions goal rows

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

theorem chosen (h : Satisfies pre owner env) : Satisfies (choices goal pre) owner env :=
  fun _ hit => h _ (List.mem_filter.mp hit).1

def solve (tests : Marked.Facts) (goal : Format Atom) (facts : Clause Atom) (rest : Profile Atom) : Bool :=
  if someRow facts tests goal || contradicts facts tests then true
  else match rest with
    | [] => false
    | fmt :: tail => fmt.all fun row => solve tests goal (row ++ facts) tail

private theorem sufficient (path : Marked.Holds env tests) (known_ : Clause.holds facts owner (Atom.value env))
    (yes : (someRow facts tests goal || contradicts facts tests) = true) :
    Format.holds goal owner (Atom.value env) := by
  rcases Bool.or_eq_true_iff.mp yes with ok | bad
  · exact achieved path known_ ok
  · exact (incompatible path known_ bad).elim

theorem solved (path : Marked.Holds env tests) (given : Satisfies rest owner env)
    (known_ : Clause.holds facts owner (Atom.value env)) (yes : solve tests goal facts rest) :
    Format.holds goal owner (Atom.value env) := by
  induction rest generalizing facts <;> unfold solve at yes <;> split at yes
  · exact sufficient path known_ (by assumption)
  · contradiction
  · exact sufficient path known_ (by assumption)
  rename_i fmt tail ih _
  obtain ⟨⟨r,mem,shape⟩,more⟩ := List.forall_mem_cons.mp given
  exact ih more ((Clause.append _ _).mpr ⟨shape,known_⟩) (List.all_eq_true.mp yes _ mem)

def works (k : Knowledge) (fmt : Format Atom) :=
  decide (fmt ∈ k.assumptions) || solve k.tests fmt (gather k.assumptions) (choices fmt k.assumptions)

theorem works_sound (valid : Knowledge.proves k owner env) (yes : works k goal) :
    Format.holds goal owner (Atom.value env) := by
  rcases Bool.or_eq_true_iff.mp yes with found | ok
  · exact valid.1 _ (of_decide_eq_true found)
  · exact solved valid.2 (chosen valid.1) (gathered valid.1) ok

def covers (k : Knowledge) (xs : Nat → Atom) (post : Profile Place) := (instantiate xs post).all (works k)

theorem covered (ok : covers k xs post) : Entails k xs post :=
  fun _ _ valid _ hit => works_sound valid (List.all_eq_true.mp ok _ hit)

def rejects (k : Knowledge) :=
  match k.tests with
  | [] => false
  | test :: tail => disagrees (Extras (gather k.assumptions) tail) test

theorem rejected (no : rejects k) : Impossible k := by
  intro owner env given
  unfold rejects at no
  have valid := given.2
  split at no
  · contradiction
  · rename_i test tail eq
    rw [eq] at valid
    obtain ⟨current,past⟩ := List.forall_mem_cons.mp valid
    exact impossible_test (extras (gathered given.1) past) current no

end Vive.Compiler.Correspondence.Lexical.Owned.Results
