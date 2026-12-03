-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Expression
import ViveProofs.Inference.Origins.Loop

/-! The independent lexical scope of each statement and binder in an authored function body. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

def inputs : Stmt → List Expr
  | .ret _ value => value.toList
  | .bind _ _ rhs | .usingOwner _ _ rhs | .unpack _ _ rhs | .capture _ rhs
  | .matchValue _ rhs _ | .patternBind _ _ rhs _ | .branch rhs _ _ | .loop rhs _ | .count _ rhs _ => [rhs]
  | .assign t rhs | .assignField t _ rhs => [.name t,rhs]
  | .store t index value => [.name t,index,value]
  | .transfer .. | .taskScope .. => []

def nextScope (bs : Scope) : Stmt → Scope
  | .bind name .. | .usingOwner _ name _ | .capture name _ => name :: bs
  | .unpack _ names _ | .patternBind _ names .. => extended bs names
  | _ => bs

def visibleAfter (bs : Scope) (body : List Stmt) := body.foldl nextScope bs

def namedBindings (names : Array Token) := names.toList.filter (·.text != "_")

def declarations : Stmt → List Token
  | .bind t .. | .usingOwner _ t _ | .capture t _ | .count t .. => [t]
  | .unpack _ names _ | .patternBind _ names .. => namedBindings names
  | .matchValue _ _ arms => arms.toList.flatMap (fun (_,names,_) => namedBindings names)
  | _ => []

def scopes (bs : Scope) : Stmt → List (Scope × Array Stmt)
  | .branch _ yes no => [(bs,yes),(bs,no)]
  | .loop _ body | .patternBind _ _ _ body | .taskScope _ body => [(bs,body)]
  | .count index _ body => [(index :: bs,body)]
  | .matchValue _ _ arms => arms.toList.map (fun (_,names,body) => (extended bs names,body))
  | _ => []

mutual
  /-- An expression uses the scope at its statement's entry. Each
      nested block receives its own additional names. A launch
      reserves its observation before its operand is checked. -/
  inductive Statement : Scope → Stmt → Key → Token → Prop
    | value (mem : e ∈ inputs st) (link : Expression bs e k token) : Statement bs st k token
    | declaration (mem : t ∈ declarations st) : Statement bs st t.toSite.key t
    | nested (mem : (scope,body) ∈ scopes bs st) (link : Block scope body.toList k token) : Statement bs st k token
    | launch (link : Expression (name :: bs) call k token) :
        Statement bs (.bind name none (.propagate op (.spawn target #[.ret site (some call)]))) k token

  /-- Later statements inherit exactly the declarations introduced
      by the preceding statement in the enclosing block. -/
  inductive Block : Scope → List Stmt → Key → Token → Prop
    | head (link : Statement bs st k tok) : Block bs (st :: rest) k tok
    | tail (link : Block (nextScope bs st) rest k tok) : Block bs (st :: rest) k tok
end

def Covers (r : Origin) (bs : Scope) (s : Stmt) := ∀ k t, Statement bs s k t → r k t
def Whole (r : Origin) (bs : Scope) (xs : List Stmt) := ∀ k t, Block bs xs k t → r k t

theorem Covers.input (h : Covers r bs s) (mem : e ∈ inputs s) : All r bs e := fun _ _ edge => h _ _ (.value mem edge)

theorem Covers.decl (h : Covers r bs s) (mem : t ∈ declarations s) : introduces r t := h _ _ (.declaration mem)

theorem Covers.child (h : Covers r bs s) (mem : (env,body) ∈ scopes bs s) : Whole r env body.toList :=
  fun _ _ edge => h _ _ (.nested mem edge)

theorem Whole.head (h : Whole r bs (st :: xs)) : Covers r bs st := fun _ _ edge => h _ _ (.head edge)
theorem Whole.tail (h : Whole r bs (st :: xs)) : Whole r (nextScope bs st) xs := fun _ _ edge => h _ _ (.tail edge)

theorem Whole.along (h : Whole r bs body) : Along (Covers r) nextScope bs body := by
  induction body generalizing bs with
  | nil => exact True.intro
  | cons s more ih => exact ⟨h.head,ih h.tail⟩

end ViveProofs.Inference.Origins
