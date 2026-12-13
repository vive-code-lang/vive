-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Conversion.Schema

/-! Recognize direct and specialized integer conversions with either
    a typed IEEE result or its raw bits. -/
namespace Vive.Compiler.Correspondence.Conversion.FromInteger

open Core
open IEEE (Precision)
open Lexical (Term Test)

abbrev signed64 := IntDomain.full ⟨true,.u64⟩

def source (d : IntDomain) :=
  widen d.rep (if d == .octet then .extend IntDomain.octet.rep (.input 0) else .input 0)

def result (p : Precision) (bits : Bool) (e : FloatTerm) :=
  Tree.accept (if bits then .encoded p e else .fp p e)

def signedTree (p : Precision) (bits : Bool) (v : Term) :=
  let neg := Term.bin .sub (.lit 0) v
  let mag := FloatTerm.ofWord (.select .less v neg v neg)
  Tree.branch (.ofCmp .le (.lit 0x8000000000000000) v) (result p bits (.neg mag)) (result p bits mag)

def tree (p : Precision) (d : IntDomain) (bits generic : Bool) :=
  let x := source d
  let signed := signedTree p bits x
  let unsigned := result p bits (.ofWord x)
  if generic then
    let choose := Term.lit (if d.rep.signed then 1 else 0)
    Tree.branch (.ofCmp .eq choose (.lit 1))
      (.branch (castTest d.rep signed64 x) signed .reject)
      (.branch (castTest d.rep .word x) unsigned .reject)
  else if d.rep.signed && d.lo < 0 then signed else unsigned

def schema (p : Precision) (ty : Ty) (d : IntDomain) (bits generic : Bool) : Schema 1 :=
  ⟨ty,if bits then .word else .fp p,tree p d bits generic⟩

structure Formula (p : Precision) (g : Checked) (q : CheckedProc) where
  ty : Ty
  domain : IntDomain
  input : ty.intDomain? = some domain
  bits : Bool
  generic : Bool
  program : Verified g q (schema p ty domain bits generic)

/-- The result precision is suggested by the reconstructed C operation.
    Validate it on the original Core graph, including all ordinary calls. -/
def recover? (p : Precision) (g : Checked) (q : CheckedProc) : Option (Formula p g q) := do
  let [a,b] := q.decl.args | none
  let ⟨d,input⟩ ← a.ty.intDomain?.attach
  let bits := b.ty == .word
  [false,true].findSome? fun generic => do
    let program ← (schema p a.ty d bits generic).program? g q
    return ⟨a.ty,d,input,bits,generic,program⟩

end Vive.Compiler.Correspondence.Conversion.FromInteger
