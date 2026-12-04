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

theorem chosen (h : Satisfies pre owner env) : Satisfies (choices goal pre) owner env :=
  fun _ hit => h _ (List.mem_filter.mp hit).1

def solve (tests : Marked.Facts) (goal : Format Atom) (facts : Clause Atom) (rest : Profile Atom) : Bool :=
  if someRow facts tests goal then true
  else match rest with
    | [] => false
    | fmt :: tail => fmt.all fun row => contradicts row tests || solve (Extras row tests) goal (row ++ facts) tail

theorem solved (path : Marked.Holds env tests) (given : Satisfies rest owner env)
    (known_ : Clause.holds facts owner (Atom.value env)) (yes : solve tests goal facts rest) :
    Format.holds goal owner (Atom.value env) := by
  induction rest generalizing facts tests <;> unfold solve at yes <;> split at yes
  · exact achieved path known_ (by assumption)
  · contradiction
  · exact achieved path known_ (by assumption)
  rename_i fmt tail ih _
  obtain ⟨⟨r,mem,shape⟩,more⟩ := List.forall_mem_cons.mp given
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp yes _ mem) with bad | ok
  · exact (incompatible path shape bad).elim
  · exact ih (extras shape path) more ((Clause.append _ _).mpr ⟨shape,known_⟩) ok

def works (k : Knowledge) (fmt : Format Atom) :=
  decide (fmt ∈ k.assumptions) || solve k.tests fmt k.facts (choices fmt k.assumptions)

theorem works_sound (valid : Knowledge.proves k owner env) (yes : works k goal) :
    Format.holds goal owner (Atom.value env) := by
  rcases Bool.or_eq_true_iff.mp yes with found | ok
  · exact valid.1 _ (of_decide_eq_true found)
  · exact solved valid.2 (chosen valid.1) (Knowledge.read valid) ok

def covers (k : Knowledge) (xs : Nat → Atom) (post : Profile Place) := (instantiate xs post).all (works k)

theorem covered (ok : covers k xs post) : Entails k xs post :=
  fun _ _ valid _ hit => works_sound valid (List.all_eq_true.mp ok _ hit)

def predicted (k : Knowledge) (t : Test) := t.known k.tests

theorem Possible.agrees (possible : Possible k t b) (got : predicted k t = some yes) : b = yes := by
  obtain ⟨_,_,val,eq⟩ := possible
  exact Option.some.inj (eq.symm.trans (Test.known_sound val.2 got))

end Vive.Compiler.Correspondence.Lexical.Owned.Results
