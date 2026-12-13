-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Schema

/-! Recognize direct and specialized integer conversions with either
    a typed IEEE result or its raw bits. -/
namespace Vive.Compiler.Correspondence.Conversion.FromInteger

open Core
open IEEE (Precision)

def source (d : IntDomain) : Lexical.Term :=
  if d == .octet then .extend IntDomain.octet.rep (.input 0) else .input 0

def tree (p : Precision) (d : IntDomain) (bits : Bool) :=
  let value := FloatTerm.ofInt d.rep (source d)
  Tree.accept (if bits then .encoded p value else .fp p value)

def schema (p : Precision) (ty : Ty) (d : IntDomain) (bits : Bool) : Schema 1 :=
  ⟨ty,if bits then .word else .fp p,tree p d bits⟩

structure Formula (p : Precision) (g : Checked) (q : CheckedProc) where
  ty : Ty
  domain : IntDomain
  input : ty.intDomain? = some domain
  bits : Bool
  program : Verified g q (schema p ty domain bits)

/-- The input word supplies an encoding of the selected integer width. -/
def encoded (p : Precision) (r : IntRep) (bits : Bool) : Schema 1 :=
  let value := FloatTerm.ofInt r (widen r (.input 0))
  ⟨.word,if bits then .word else .fp p,.accept (if bits then .encoded p value else .fp p value)⟩

structure Encoding (p : Precision) (graph : Checked) (q : CheckedProc) where
  rep : IntRep
  bits : Bool
  program : Verified graph q (encoded p rep bits)

inductive Conversion (g : Checked) (q : CheckedProc) where
  | declared (p : Precision) (value : Formula p g q)
  | encoding (p : Precision) (value : Encoding p g q)

/-- Inspect the published leaf, even if the worker computed another
    floating precision first. Both interpretations use the same walk. -/
def recover? (g : Checked) (q : CheckedProc) : Option (Conversion g q) := do
  let [a,_] := q.decl.args | none
  let ⟨d,input⟩ ← a.ty.intDomain?.attach
  let ⟨actual,walk⟩ ← readProgram g q 1 .reject
  let (p,r,bits) ← match actual with
    | .accept (.fp p (.ofInt r _)) => some (p,r,false)
    | .accept (.encoded p (.ofInt r _)) => some (p,r,true)
    | _ => none
  let verify := fun (s : Schema 1) =>
    if ok : Interface q.decl s ∧ actual = s.tree then
      some (⟨ok.1,ok.2 ▸ walk⟩ : Verified g q s)
    else none
  if let some proof := verify (schema p a.ty d bits) then
    return .declared p ⟨a.ty,d,input,bits,proof⟩
  let proof ← verify (encoded p r bits)
  return .encoding p ⟨r,bits,proof⟩

end Vive.Compiler.Correspondence.Conversion.FromInteger
