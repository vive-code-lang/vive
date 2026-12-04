-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Structural.Compare
import ViveProofs.Libraries.Authored.Structural.Owners
import Vive.Compiler.Correspondence.Equality

/-! Public folding, ordering and equality contracts share one key
    semantics across the word, octet and owning-word sequence types. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Structural
open Reference Reference.Library IndexedSort
open StructuralKeys (Plan Relation)

inductive Key where
  | scalar (byte : Bool)
  | owner
def Key.plan : Key → Plan | .scalar b => Scalars.plan b | .owner => .owner
def Key.parse : String → Option Key
  | "word" => some (.scalar false)
  | "u8" => some (.scalar true)
  | "owner" => some .owner
  | _ => none
def Key.domain : Key → String
  | .scalar false => "word operands"
  | .scalar true => "octet operands"
  | .owner => "word sequences of representable length, with arbitrary allocation identities"
def Key.folding (p : Checked) (q : CheckedProc) (shared : Bool) :
    (k : Key) → Option (Verified (fold shared k.plan) p q)
  | .scalar b => Scalars.fold? p q b shared
  | .owner => Owners.fold? p q shared
def Key.related (p : Checked) (q : CheckedProc) (shared : Bool) (op : Relation) :
    (k : Key) → Option (Verified (relates shared op k.plan) p q)
  | .scalar b => Scalars.relate? p q b shared op
  | .owner => Owners.relate? p q shared op

private def frame := "preserves the operands and memory"
def folding (k : Key) (shared : Bool) := relation "StructuralKeys.Plan.fold"
  (k.domain ++ " and an arbitrary initial state")
  "folds key words in order with the word FNV update, prefixing an owner’s elements by their length"
  "total" frame (fold shared k.plan) (fun p q => k.folding p q shared)
def related (k : Key) (shared : Bool) (op : Relation) :=
  let out := match op with
    | .order => "returns 0, 1 or 2 for less, equal or greater, with lexicographic order on owners"
    | .equality => if shared then "bit iff the keys have equal contents" else "succeeds iff the keys have equal contents"
  let fail := if op == .equality && !shared then "refuses on different contents" else "total"
  relation "StructuralKeys.Answer" k.domain out fail frame (relates shared op k.plan) (fun p q => k.related p q shared op)

namespace Hash
open StructuralKeys.Fold
structure Arg where
  value : UInt64
  mem : Memory
  policy : RunPolicy
def unary (f : UInt64 → UInt64) (r : Arg) : Requirement :=
  ⟨StructuralKeys.Fold.unary r.value,r.mem,r.policy,StructuralKeys.Owned.output true (StructuralKeys.Fold.unary (f r.value)) r.mem⟩
def verified (h : Unary p q f) : Verified (unary f) p q := ⟨by
  intro r
  obtain ⟨n,run_⟩ := h r.policy r.mem r.value
  exact ⟨n,_,_,_,run_,rfl,rfl,rfl⟩⟩
def seed := relation "StructuralKeys.seed" "arbitrary word" "returns 14695981039346656037"
  "total" "preserves memory" (unary (fun _ => StructuralKeys.seed))
  (fun _ q => (body? q seedCode 0).map fun b => verified (seeded b.down))
def finish := relation "Vive.Collections.mixKey" "arbitrary word" "applies the word hash finalizer"
  "total" "preserves memory" (unary Vive.Collections.mixKey)
  (fun _ q => (body? q mixCode 1).map fun b => verified (finalizer b.down))
end Hash

def parse (name ty : String) (shared : Bool) : Option Rule :=
  match Key.parse ty,name with
  | some k,"compare" => some (related k shared .order)
  | some k,"equal" => some (related k shared .equality)
  | some k,"fold" => some (folding k shared)
  | _,_ => none
def registry : Registry
  | "hash_seed",[] => some Hash.seed
  | "hash_finish",[] => some Hash.finish
  | name,[] => match name.splitOn "_" with
    | [n,t] => parse n t false
    | [n,"ref",t] => parse n t true
    | _ => none
  | _,_ => none
end Structural

end ViveProofs.Libraries.Authored
