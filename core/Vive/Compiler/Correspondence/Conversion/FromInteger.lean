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

/-- The result precision is suggested by the reconstructed C operation.
    Validate it on the original Core graph, including all ordinary calls. -/
def recover? (p : Precision) (g : Checked) (q : CheckedProc) : Option (Formula p g q) := do
  let [a,b] := q.decl.args | none
  let ⟨d,input⟩ ← a.ty.intDomain?.attach
  let bits := b.ty == .word
  let program ← (schema p a.ty d bits).program? g q
  return ⟨a.ty,d,input,bits,program⟩

end Vive.Compiler.Correspondence.Conversion.FromInteger
