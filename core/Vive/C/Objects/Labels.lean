-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.MemberNames
import Vive.Identifier
import Vive.C.Scalar.Names

namespace Vive.C.Objects

/-- Identifiers accepted by the target's lvalue reader. -/
abbrev Label := {name : String // Identifier.valid name ∧ Scalar.Lexer.identifier name}

def Label.read? (s : String) : Option Label :=
  if h : Identifier.valid s ∧ Scalar.Lexer.identifier s then some ⟨s,h⟩ else none

/-- Field spelling along the inline layout of an object. An empty subtree
    uses the worker's ordinal names. Arrays share one element subtree. -/
inductive Labels where
  | indexed
  | array (elem : Labels)
  | product (names : Array Label) (fields : Array Labels)
  deriving Inhabited

namespace Labels

def isIndexed : Labels → Bool
  | .indexed => true
  | _ => false

def names : Labels → Array Label
  | .product ns _ => ns
  | _ => #[]

def field (p : Labels) (i : Nat) : String :=
  if let some s := p.names[i]? then s.val else memberName i

def child (p : Labels) (i : Nat) : Labels :=
  match p with
  | .product _ fs => fs[i]?.getD .indexed
  | _ => .indexed

def element : Labels → Labels
  | .array item => item
  | _ => .indexed

def aggregate (ns : Array Label) (children : Array Labels) :=
  if ns.isEmpty && children.all (·.isIndexed) then .indexed else Labels.product ns children

def repeated (elem : Labels) :=
  if elem.isIndexed then .indexed else Labels.array elem

def descend (p : Labels) (base : String) (rev : List Nat) : String :=
  if p.isIndexed then rev.foldr (fun i s => s ++ ".f" ++ toString i) base
  else (rev.foldr (fun i (at_,s) => (at_.child i,s ++ "." ++ at_.field i)) (p,base)).2

end Labels
end Vive.C.Objects
