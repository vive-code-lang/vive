-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Projection
import Vive.Surface.Types.Cases

/-! A typed pattern selects named fields from one record or active
    alternative. Wildcards leave the corresponding payload unbound. -/
namespace Vive.Compiler.Correspondence.Lexical
abbrev Bindings := List (Surface.Token × Projection)

structure Pattern where
  ordinal : Nat
  bindings : Bindings

def Bindings.read (tokens : Array Surface.Token) (ps : List Projection) : Except String Bindings :=
  if tokens.size = ps.length then
    .ok ((tokens.toList.zip ps).filter (·.1.text != "_"))
  else .error "pattern arity differs from the declared payload"

def Pattern.read (t : Surface.TypeEnv) (ty : Surface.Ty) (tag : Surface.Token) (names : Array Surface.Token) :
    Except String Pattern := do
  let some ((_,types),i) := (t.matchCases ty).toList.zipIdx.find? (·.1.1 == tag.text)
    | throw s!"unknown alternative '{tag.text}'"
  let fields ← types.toList.mapM (Shape.read t)
  return ⟨i,← Bindings.read names (Projection.parts 1 fields)⟩

def Bindings.record (t : Surface.TypeEnv) (ty : Surface.Ty) (names : Array Surface.Token) :
    Except String Bindings := do
  read names ((← Projection.fields t ty).map Prod.snd)

end Vive.Compiler.Correspondence.Lexical
