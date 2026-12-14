-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Keys.Kind
import ViveProofs.Libraries.StructuralKeys.Owned
import ViveProofs.Libraries.StructuralKeys.Reader.Traversals

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

abbrev Kind := Vive.Core.Keys.Kind

/-- Only borrowed ordering grants a projection over a resource. -/
def useOf : Kind → Use
  | .compareRef => .ordering
  | _ => .structural

/-- Contract for each worker requested by the production specialization.
    The equality instruction branches on the answer for owned operands
    and writes a bit for references. -/
def Meaning : Kind → Checked → CheckedProc → Plan → Prop
  | .compareRef => Related .order
  | .equalRef => Related .equality
  | .foldRef => Folding
  | .hashRef => Hashing
  | .equal => Owned.Equal
  | .compare => Owned.Ordered
  | .hash => Owned.Hashed

def worker [DecidableEq Instr] (kind : Kind) (p : Checked) (q : CheckedProc) (k : Plan) :
    Option (PLift (Meaning kind p q k)) :=
  match kind with
  | .compareRef => relate p q .order k
  | .equalRef => relate p q .equality k
  | .foldRef => Fold.inspect p q k
  | .hashRef => inspectHash p q k
  | .equal => match k with
    | .atom (.integer r) => (body? q (IndexedSort.Keys.Integer.equalCode r false) 2).map fun b => ⟨Owned.integerEqual b.down⟩
    | .atom .octet => (body? q (IndexedSort.Keys.Integer.equalCode IntDomain.octet.rep false) 2).map fun b => ⟨Owned.octetEqual b.down⟩
    | k => do
      let t ← target p q 3
      let child ← relate p t.proc .equality k
      let body ← body? q (Owned.equalCode t.name) 3
      return ⟨Owned.equal t child.down body.down⟩
  | .compare => match k with
    | .atom (.integer r) => (body? q (IndexedSort.Keys.Integer.code r false) 2).map fun b => ⟨Owned.integer b.down⟩
    | .atom .octet => (body? q (IndexedSort.Keys.Integer.code IntDomain.octet.rep false) 2).map fun b => ⟨Owned.octet b.down⟩
    | k => do
      let t ← target p q 2
      let child ← relate p t.proc .order k
      let body ← body? q (Owned.orderCode t.name) 2
      return ⟨Owned.ordered t child.down body.down⟩
  | .hash => do
    let t ← target p q 1
    let child ← inspectHash p t.proc k
    let body ← body? q (Owned.hashCode t.name) 1
    return ⟨Owned.hashed t child.down body.down⟩

structure Witness (rs : List Record) (p : Checked) (q : CheckedProc) (kind : Kind) (ty : Ty) where
  ordinary : q.decl.nativeLeaf = none
  plan : Plan
  declared : Declared rs (useOf kind) ty plan
  meaning : Meaning kind p q plan

/-- The number of distinct selected workers supplies the search depth
    for the finite nominal traversal. A successful witness describes
    a complete type tree and all referenced instructions. -/
def inspect [DecidableEq Instr] (rs : List Record) (p : Checked) (q : CheckedProc) (kind : Kind) (ty : Ty) :
    Result (Witness rs p q kind ty) := do
  let some plan := infer rs (useOf kind) p.procs.length ty
    | throw s!"{ty.spelling}: no declared {kind.name} traversal"
  let some valid := worker kind p q plan
    | throw s!"{q.decl.name}: unsupported {kind.name} implementation for {ty.spelling}"
  if local_ : q.decl.nativeLeaf.isNone then return ⟨Option.isNone_iff_eq_none.mp local_,plan.val,plan.property,valid.down⟩
  throw s!"{q.decl.name}: expected an ordinary worker"

theorem Witness.agrees (a : Witness rs p left op ty) (b : Witness rs g right kind ty) : a.plan = b.plan :=
  a.declared.unique b.declared

theorem Witness.atPlan (s : Witness rs p q op ty) (meaning : Declared rs use ty k) : Meaning op p q k :=
  s.declared.unique meaning ▸ s.meaning

end ViveProofs.Libraries.StructuralKeys
