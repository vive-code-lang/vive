-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Forwarded
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination.Draining
import ViveProofs.Expressions.Resources.Divergence

/-!
# A checked postcondition for the supplier's public reply

The size law selects declarations with a certified reduction
of their receiver on every positive return. The proof uses
the actual supplier from the independent source documents
and the declared public projection. It applies to a reply
in the lexical call tree under any native oracle.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned
open ViveProofs.Expressions.Resources (Meaning)
open Exact.Termination (Positions Answers smaller)

def Reduced (src : Meaning) (w : Weight) (name : String) (i : Nat) :=
  ∀ {σ} policy (oracle : Provider.Oracle σ) {args m h out b k tree},
    Exact.ProducesTree src.program (src.supply policy oracle) name args m h true out b k tree →
      w out[i]! < w args[i]!

theorem reducedReply {src : Meaning} (opaque_ : src.program.definition name = none)
    (found : Machine.findProc src.suppliers name = .ok q) (local_ : q.decl.nativeLeaf = none)
    (returned : Reduces src.suppliers w q i) (seen : (src.program.contracts name).projection.contains i) :
    Reduced src w name i := by
  rintro σ policy oracle args m h out b k tree ⟨_,proof⟩
  obtain ⟨⟨_,raw,rfl⟩,_⟩ := proof.outside opaque_
  rw [Exact.Projection.slot,if_pos seen]
  generalize tag : true = bit at raw
  cases raw with
  | native hit leaf _ => cases Except.ok.inj (hit.symm.trans found); rw [local_] at leaf; contradiction
  | worker hit _ body =>
    cases Except.ok.inj (hit.symm.trans found)
    cases tag
    exact returned _ _ (leaves body)

abbrev Reader (g : Checked) (w : Weight) := (q : CheckedProc) → Option ((i : Nat) × PLift (Reduces g w q i))
abbrev Policy (src : Meaning) (w : Weight) := (n : String) → Option ((i : Nat) × PLift (Reduced src w n i))

def reports (src : Meaning) (reader : Reader src.suppliers w) : Policy src w := fun name => do
  match opaque_ : src.program.definition name with
  | some _ => none
  | none =>
    match found : Machine.findProc src.suppliers name with
    | .error _ => none
    | .ok q =>
      if local_ : q.decl.nativeLeaf.isNone then
        let ⟨i,proof⟩ ← reader q
        if public_ : (src.program.contracts name).projection.contains i then
          return ⟨i,⟨reducedReply opaque_ found (Option.isNone_iff_eq_none.mp local_) proof.down public_⟩⟩
      none

def positions (reports : Policy src w) : Positions := fun name bit =>
  if bit then (reports name).toList.map (fun x => (x.1,x.1)) else []

theorem approved {src : Meaning} (reports : Policy src w) (oracle : Provider.Oracle σ) :
    Answers src.program (src.supply policy oracle) (smaller w (positions reports)) := by
  intro name args m h bit out b k tree proof p mem
  cases bit <;> simp [positions] at mem
  cases result : reports name with
  | none => simp [result] at mem
  | some x =>
    simp [result] at mem
    cases mem
    exact x.2.down _ _ proof

structure Assigned (src : Meaning) where
  weight : Weight
  policy : Policy src weight

def Assigned.measure (a : Assigned src) : Exact.Termination.Measure := ⟨a.weight,positions a.policy⟩

def proposals (src : Meaning) : List (Assigned src) :=
  [⟨count,reports src (pop? src.suppliers)⟩,⟨enclosed mass,reports src (deque? src.suppliers)⟩]

def measures (src : Meaning) := (proposals src).map Assigned.measure

theorem proposals_approved {src : Meaning} (oracle : Provider.Oracle σ) :
    Answers src.program (src.supply policy oracle) (Exact.Termination.together (measures src)) := by
  intro n args mem h bit out b k tree run metric chosen
  obtain ⟨source,_,rfl⟩ := List.mem_map.mp chosen
  exact approved source.policy oracle run

end ViveProofs.Ownership.Termination
