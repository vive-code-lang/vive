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
private def arg (x : UInt64) : Slots := #[word x]

def unary (f : UInt64 → UInt64) (r : Arg) : Requirement :=
  ⟨arg r.value,r.mem,r.policy,Post.exact true (arg (f r.value)) r.mem⟩

private def seedCode : List Instr := [.step (.set 0 (.lit StructuralKeys.seed)) 1 1,.ret true]

private def mixCode : List Instr :=
  let shift := fun n => [Op.bin .shr 1 (.reg 0) (.lit n),Op.bin .xor 0 (.reg 0) (.reg 1)]
  let mul := fun n => [Op.bin .mul 0 (.reg 0) (.lit n)]
  let ops := shift 30 ++ mul 13787848793156543929 ++ shift 27 ++ mul 10723151780598845931 ++ shift 31
  ops.zipIdx.map (fun (op,i) => .step op (i+1) (i+1)) ++ [.ret true]

private def seeded (body : Body q seedCode 0) : Verified (unary (fun _ => StructuralKeys.seed)) p q := ⟨by
  intro r
  refine Produces.start body (n := 1) (s := Bank.empty.put 0 r.value) ?_ rfl
  refine At.write (body.site 0) 0 StructuralKeys.seed rfl ?_
  exact At.finish (body.site 1) (arg StructuralKeys.seed) rfl ⟨rfl,rfl,rfl⟩⟩

private def finalized (body : Body q mixCode 1) : Verified (unary Vive.Collections.mixKey) p q := ⟨by
  intro r
  refine Produces.start body (n := 2) (s := Bank.empty.put 0 r.value) ?_ rfl
  iterate 8 refine binary (body.site _) _ _ rfl rfl ?_
  exact At.finish (body.site 8) (arg (Vive.Collections.mixKey r.value)) rfl ⟨rfl,rfl,rfl⟩⟩

def seed := relation "StructuralKeys.seed" "arbitrary word" "returns 14695981039346656037"
  "total" "preserves memory" (unary (fun _ => StructuralKeys.seed))
  (fun _ q => (body? q seedCode 0).map fun b => seeded b.down)
def finish := relation "Vive.Collections.mixKey" "arbitrary word" "applies the word hash finalizer"
  "total" "preserves memory" (unary Vive.Collections.mixKey)
  (fun _ q => (body? q mixCode 1).map fun b => finalized b.down)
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
