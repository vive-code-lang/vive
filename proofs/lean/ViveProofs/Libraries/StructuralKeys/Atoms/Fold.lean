-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ProductKey.Integer.Fold
import ViveProofs.Libraries.StructuralKeys.Fold

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

namespace Scalar.Fold

private def plainWord (a : Atom) := a matches .word

def code (kind : Vive.Core.Keys.Kind) (a : Atom) := Digest.code kind a.rep (plainWord a)

theorem bits (ready : Atom.Ready a x) : Keys.Integer.bits a.rep x = a.bits x := by
  rw [Keys.Integer.bits,← Atom.decode ready]
  cases a with
  | integer => rfl
  | word | octet =>
    change intWord (Keys.value x).toNat = Keys.value x
    rw [← IntDomain.decode_word]
    exact IntRep.encode_decode64 false _

def digest (folding : Bool) (k : Plan) : Value → UInt64 → UInt64 :=
  if folding then k.fold else fun x _ => k.hash x

private theorem input (ready : Atom.Ready a x) : Digest.Ready a.rep (plainWord a) x (a.bits x) := by
  cases a
  case word =>
    obtain ⟨w,rfl⟩ := ready
    exact .word
  all_goals
    rw [←bits ready]
    exact .integer (fun h => (Atom.plain ready).read h)

private theorem borrowed (body : Body q (code (Digest.kind folding) a) (Digest.locals (plainWord a))) :
    Transform p q (.atom a) (digest folding (.atom a)) := by
  intro pol m x ready state
  have ran := Digest.computed (p:=p) (pol:=pol) (m:=m) body (input ready) state
  cases folding <;> exact ⟨_,ran⟩

def inspect [DecidableEq Instr] (p : Checked) (q : CheckedProc) (a : Atom) (folding : Bool) :
    Option (PLift (Transform p q (.atom a) (digest folding (.atom a)))) :=
  (body? q (code (Digest.kind folding) a) (Digest.locals (plainWord a))).map fun b => ⟨borrowed b.down⟩

end Scalar.Fold

end ViveProofs.Libraries.StructuralKeys
