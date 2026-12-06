-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Receipt

/-! Occurrence rules consume the contract and ordered operand
    types from a source typing. They assign a type to each
    expression and binding site, mark stored expressions,
    and select the callee for ordinary procedure calls. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

mutual
  inductive Value (reg : Catalog) : Expr → Ty → Receipt → Prop
    | literal : Value reg (.literal s n) t (record s.toSite t)
    | boolean : Value reg (.boolean s b) boolTy (record s boolTy)
    | name : Value reg (.name n) t (reference n t)
    | unary (inner : Value reg a ty xs) : Value reg (.unary op a) ty (xs ++ unaryTail op ty)
    | binary (left : Value reg a arg xs) (right : Value reg b arg ys) (test : logic op → arg = boolTy) :
      Value reg (.binary op a b) ty ((xs ++ ys) ++ binaryTail op arg ty)
    | call (head : reg.domains fn = none) (contract_ : reg.procedures fn.text = some ⟨types,ret⟩) (actuals : Arguments reg args.toList types xs) :
      Value reg (.call fn args) ret (xs ++ proc fn ret)
    | convert (head : reg.domains fn = some dest) (arg : Value reg e t xs) :
      Value reg (.call fn #[e]) dest (xs ++ conversion fn dest t)

  inductive Arguments (reg : Catalog) : List Expr → List Ty → Receipt → Prop
    | nil : Arguments reg [] [] skip
    | cons (val : Value reg a t xs) (tail : Arguments reg args ts ys) :
      Arguments reg (a::args) (t::ts) ((xs ++ save a) ++ ys)
end

def bindingTail (n : Token) (e : Expr) (ty : Ty) := (demand ty ++ label n ty) ++ save e
def assignment (n : Token) (e : Expr) (ty : Ty) (xs : Receipt) := (label n ty ++ xs) ++ (save e ++ demand ty)
def countTail (n : Token) (e : Expr) (ty : Ty) := (demand ty ++ save e) ++ label n ty

mutual
  inductive Command (reg : Catalog) (ret : Ty) : Stmt → Receipt → Prop
    | result (val : Value reg e ret xs) : Command reg ret (.ret s (some e)) (xs ++ save e)
    | bind (val : Value reg e ty xs) : Command reg ret (.bind n hint e) (xs ++ bindingTail n e ty)
    | assign (val : Value reg e ty xs) : Command reg ret (.assign n e) (assignment n e ty xs)
    | branch (test : Value reg e boolTy xs) (yes : Script reg ret a.toList ys) (no : Script reg ret b.toList ns) :
      Command reg ret (.branch e a b) ((xs ++ ys) ++ ns)
    | loop (test : Value reg e boolTy xs) (body : Script reg ret a.toList ys) :
      Command reg ret (.loop e a) (xs ++ ys)
    | count (end_ : Value reg e ty xs) (body : Script reg ret a.toList ys) :
      Command reg ret (.count n e a) ((xs ++ countTail n e ty) ++ ys)
    | transfer : Command reg ret (.transfer t) skip

  inductive Script (reg : Catalog) (ret : Ty) : List Stmt → Receipt → Prop
    | nil : Script reg ret [] skip
    | cons (cmd : Command reg ret s xs) (tail : Script reg ret sts ys) : Script reg ret (s::sts) (xs ++ ys)
end

end ViveProofs.Inference.Bodies.Occurrences
