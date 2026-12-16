-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Addresses
import Vive.Compiler.Correspondence.Framed.CallInputs

/-! Recover the original tokens of a place operand, its lexical
    binding and the declaration path used to read its value. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token)

inductive Chain : Expr → List Token → Prop
  | name : Chain (.name t) [t]
  | field (base : Chain e ts) : Chain (.field e k) (ts ++ [k])

private theorem suffix (e : Expr) (fs : List String) :
    e.members Token.text false (fs ++ ks) =
      (e.members Token.text false fs).map id (· ++ ks) := by
  cases e with
  | field base k => exact suffix base (k.text::fs)
  | _ => rfl
termination_by e

private theorem components_field (base : Expr) (k : Token) :
    components (.field base k) = (components base).map (· ++ [k.text]) := by
  unfold components
  rw [Expr.members]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have fields := suffix (ks := [k.text]) base []
  simp only [List.nil_append] at fields
  rw [fields]
  obtain ⟨e,keys⟩ := base.members Token.text
  cases e <;> rfl

theorem Chain.names (written : Chain e ts) : components e = some (ts.map (·.text)) := by
  induction written with
  | name => rfl
  | field _ ih => simp [components_field,ih]

theorem Chain.of_components {e : Expr} (read_ : components e = some ns) :
    ∃ ts, Chain e ts ∧ ts.map (·.text) = ns := by
  cases e with
  | name k => cases read_; exact ⟨_,.name,rfl⟩
  | field base k =>
    rw [components_field] at read_
    obtain ⟨parts,hit,rfl⟩ := Option.map_eq_some'.mp read_
    obtain ⟨ts,chain,eq⟩ := Chain.of_components hit
    exact ⟨_,.field chain,by simp [eq]⟩
  | _ => cases read_
termination_by e

def PlaceScope.Spells (scope : PlaceScope) (e : Expr) (root : String) (keys : List String) :=
  ∃ ts, Chain e ts ∧ (scope.names.place (".".intercalate (ts.map (·.text)))).splitOn "." = root::keys

theorem PlaceScope.path_iff {scope : PlaceScope} :
    scope.path? e = some (root,keys) ↔ scope.Spells e root keys := by
  unfold path?
  constructor
  · intro found
    obtain ⟨ns,hit,next⟩ := Option.bind_eq_some.mp found
    obtain ⟨ts,wrote,rfl⟩ := Chain.of_components hit
    split at next
    · rename_i key
      cases next
      exact ⟨ts,wrote,key⟩
    · contradiction
  · rintro ⟨ts,chain,key⟩
    simp [chain.names,key]

theorem PlaceScope.loan_iff {scope : PlaceScope} :
    scope.loan? e = some (base,fields) ↔
      ∃ op arg, e = .unary op arg ∧ op.text = "&" ∧ scope.Spells arg base fields := by
  cases e with
  | unary op arg => by_cases h : op.text = "&" <;> simp [loan?,h,path_iff,and_assoc]
  | _ => simp [loan?]

theorem Address.direct_iff {scope : PlaceScope} :
    direct script scope e = some (base,fields) ↔
      ∃ op arg keys, e = .unary op arg ∧ ((op.text = "edit" ∨ op.text = "move") ∧ literal? e = none) ∧
        scope.Spells arg base keys ∧ storagePath script (base,keys) = (base,fields) := by
  cases e with
  | unary op arg =>
    by_cases literal : literal? (.unary op arg) = none
    case neg => simp [direct,literal]
    by_cases h : op.text = "edit" ∨ op.text = "move" <;>
      simp [direct,h,literal,Option.map_eq_some',Prod.exists,storagePath,PlaceScope.path_iff,and_assoc]
    constructor
    · rintro ⟨_,keys,spells,rfl,selected⟩
      exact ⟨keys,spells,selected⟩
    · rintro ⟨keys,spells,selected⟩
      exact ⟨base,keys,spells,rfl,selected⟩
  | _ => simp [direct]

theorem PlaceScope.field_iff {scope : PlaceScope} :
    scope.field? e = some (base,keys) ↔
      (∃ expr tok, e = .field expr tok) ∧ scope.Spells e base keys ∧ keys ≠ [] ∧
        ∃ ty leaf, scope.types[base]? = some ty ∧ scope.hostRecord ty = false ∧
          scope.shapes.project ty keys = .ok leaf ∧ scope.shapes.isWord leaf := by
  have h : scope.declaresWord (base,keys) = true ↔
      keys ≠ [] ∧ ∃ ty leaf, scope.types[base]? = some ty ∧ scope.hostRecord ty = false ∧
        scope.shapes.project ty keys = .ok leaf ∧ scope.shapes.isWord leaf := by
    unfold declaresWord
    cases scope.types[base]? with
    | none => simp
    | some ty =>
      simp
      cases scope.shapes.project ty keys <;> simp [Except.toOption]
  cases e with
  | field expr tok =>
    rw [field?,Option.filter_eq_some,Option.mem_def,path_iff,h]
    simp
  | _ => simp [field?]

end Vive.Compiler.Correspondence.Framed
