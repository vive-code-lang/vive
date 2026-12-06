-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Model

/-! Build named argument terms from a checked source declaration
    and its requested type arguments. Product fields retain their
    declared order; loan and collection constructors remain explicit. -/
namespace Vive.Core.Reference.Library.Collection

namespace Derive

private def view (k : Form) (name : String) := store ⟨k,name⟩

private abbrev Recipe := String → Term
private abbrev Names := String → List Recipe → Recipe
private abbrev Params := List (String × Recipe)

mutual
private def shape (r : Names) (env : Params) : Ty → Recipe
  | .ref ty => fun id => (shape r env ty id).ref
  | .named type args => r type (shapes r env args)
  | .var a => (env.lookup a).getD object
  | .owner => view .owner
  | .span => view .span
  | .bytes | .mutbytes | .packedBytes .. => view .bytes
  | .buf .octet => view .octetBuffer
  | .buf _ => view .buffer
  | .slots _ => view .sparse
  | .slice .octet => view .octetSlice
  | .slice _ => view .slice
  | .compact _ => view .compact
  | .octet => octet ∘ arg
  | .word | .integer _ | .boolean => bits ∘ arg
  | _ => object
private def shapes (r : Names) (env : Params) : List Ty → List Recipe
  | [] => []
  | t::ts => shape r env t :: shapes r env ts
end

-- Acyclic record products expand through at most one visit to each
-- declaration. Type arguments supply their own independent recipes.
private def products (rs : List Record) : Nat → Names
  | 0,_,_ => object
  | n+1,type,args => match rs.find? (·.name==type) with
    | some r => if r.cases.isEmpty && !r.isHostOwned && !r.isHostView then
        fun id => tuple (r.fields.map fun f => shape (products rs n) (r.params.zip args) f.ty (id++"."++f.name))
      else object
    | none => object

def inputs (p : Checked) (q : CheckedProc) (types : List Ty) : Fields :=
  let layout := products p.records p.records.length
  let env := q.decl.params.zip (shapes layout [] types)
  q.decl.args.map fun v => if v.live then some (shape layout env v.ty v.name) else none
end Derive

end Vive.Core.Reference.Library.Collection
