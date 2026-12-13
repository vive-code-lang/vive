-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Qualified
import Vive.Surface.Elaboration.Problem

/-! Private-input discovery and body checking use the same call head. A
    contextual alternative can hide a helper with the same spelling. -/
namespace Vive.Surface.Elaboration.Calls

structure Scope where
  env : TypeEnv
  binder? : Option Ty
  templates : Std.HashMap String NumericTemplate
  signatures : Std.HashMap String Signature

inductive Target where
  | alternative (result : Ty) (index : Nat)
  | record (type : Ty)
  | conversion (type : Ty)
  | template (decl : NumericTemplate)
  | procedure (header : Signature)
  | unknown

private def alternative? (env : TypeEnv) (ty : Ty) (tag : String) : Option (Ty × Nat) := do
  let i ← (env.alternatives ty).findIdx? (·.1 == tag)
  return (ty,i)

def Scope.tag? (s : Scope) (expected : Option Ty) (t : Token) : Option (Ty × Nat) := do
  alternative? s.env (← expected) t.tagName

def First (env : TypeEnv) (t : Token) (ty : Ty) (i : Nat) :=
  let alts := env.alternatives ty
  ∃ h : i < alts.size, alts[i].1 = t.tagName ∧ ∀ j, (lt : j < i) → alts[j].1 ≠ t.tagName

theorem tag_iff (s : Scope) (expected : Option Ty) (t : Token) (ty : Ty) (i : Nat) :
    s.tag? expected t = some (ty,i) ↔ expected = some ty ∧ First s.env t ty i := by
  cases expected with
  | none => simp [Scope.tag?]
  | some actual =>
    unfold Scope.tag?
    change ((s.env.alternatives actual).findIdx? (·.1 == t.tagName)).bind
      (fun k => some (actual,k)) = some (ty,i) ↔ _
    have hit : (s.env.alternatives actual).findIdx? (·.1 == t.tagName) = some i ↔ First s.env t actual i := by
      simp only [Array.findIdx?_eq_some_iff_getElem,First,beq_iff_eq]
    by_cases eq : actual = ty
    · subst ty
      rw [← hit]
      cases (s.env.alternatives actual).findIdx? (·.1 == t.tagName) <;> simp
    · cases (s.env.alternatives actual).findIdx? (·.1 == t.tagName) <;> simp [eq]

/-- A linked constructor names its canonical sum and keeps the authored
    qualified spelling. A single-file call still has its lexical owner. -/
def qualifiedSum? (t : Token) : Option (String × String) :=
  match t.role with
  | .sumTag source => some (t.text,Identifier.short source)
  | .ordinary | .qualified _ => Identifier.qualified t.text
  | _ => none

def qualifiedTag? (env : TypeEnv) (t : Token) : Option (Ty × Nat) := do
  let (owner,tag) ← qualifiedSum? t
  alternative? env (.named owner) tag

def Qualified (env : TypeEnv) (t : Token) (ty : Ty) (i : Nat) :=
  ∃ owner tag, qualifiedSum? t = some (owner,tag) ∧ ty = .named owner ∧ First env (t.toSite.token tag) ty i

theorem qualified_iff (s : Scope) (t : Token) (ty : Ty) (i : Nat) :
    qualifiedTag? s.env t = some (ty,i) ↔ Qualified s.env t ty i := by
  cases name : qualifiedSum? t with
  | none => simp [qualifiedTag?,Qualified,name]
  | some pair =>
    obtain ⟨owner,tag⟩ := pair
    have eq : qualifiedTag? s.env t = s.tag? (some (.named owner)) (t.toSite.token tag) := by
      rw [qualifiedTag?, name]
      rfl
    rw [eq, tag_iff]
    simp only [Qualified,name,Option.some.injEq,Prod.mk.injEq]
    constructor
    · rintro ⟨h,hit⟩; exact ⟨owner,tag,⟨rfl,rfl⟩,h.symm,hit⟩
    · rintro ⟨_,_,⟨rfl,rfl⟩,h,hit⟩; exact ⟨h.symm,hit⟩

def Scope.numeric (s : Scope) (t : Token) :=
  s.env.converts t || s.binder? == some (s.env.asType t.text)

@[inline] def Scope.declared (s : Scope) (t : Token) : Target :=
  let ty := s.env.asType t.text
  if s.env.isRecord ty then .record ty
  else if s.numeric t then .conversion ty
  else if let some (ty,i) := qualifiedTag? s.env t then .alternative ty i
  else match s.templates[t.text]? with
    | some d => .template d
    | none => match s.signatures[t.text]? with
      | some f => .procedure f
      | none => .unknown

/-- A name denotes its record, domain, qualified alternative, template
    or procedure, in that priority. A declared type never resolves as a callable. -/
def Named (s : Scope) (t : Token) (target : Target) : Prop :=
  let ty := s.env.asType t.text
  let ordinary := s.env.isRecord ty = false ∧ s.numeric t = false ∧ qualifiedTag? s.env t = none
  match target with
  | .alternative result i => s.env.isRecord ty = false ∧ s.numeric t = false ∧
      Qualified s.env t result i
  | .record r => s.env.isRecord ty ∧ ty = r
  | .conversion d => s.env.isRecord ty = false ∧ s.numeric t ∧ ty = d
  | .template d => ordinary ∧ s.templates[t.text]? = some d
  | .procedure f => ordinary ∧ s.templates[t.text]? = none ∧ s.signatures[t.text]? = some f
  | .unknown => ordinary ∧ s.templates[t.text]? = none ∧ s.signatures[t.text]? = none

private theorem declared_iff (s : Scope) (t : Token) (target : Target) :
    s.declared t = target ↔ Named s t target := by
  cases rec_ : s.env.isRecord (s.env.asType t.text)
  · cases num : s.numeric t
    · cases tag : qualifiedTag? s.env t with
      | some pair => cases pair; cases target <;> simp [Named,Scope.declared,rec_,num,← qualified_iff s t,tag]
      | none =>
        cases tem : s.templates[t.text]? <;> cases sig : s.signatures[t.text]? <;>
          cases target <;> simp [Named,Scope.declared,rec_,num,← qualified_iff s t,tag,tem,sig]
    · cases target <;> simp [Named,Scope.declared,rec_,num]
  · cases target <;> simp [Named,Scope.declared,rec_]

def Selects (s : Scope) (expected : Option Ty) (t : Token) (target : Target) : Prop :=
  (∃ ty i, expected = some ty ∧ First s.env t ty i ∧ target = .alternative ty i) ∨
    ((∀ ty i, expected = some ty → ¬First s.env t ty i) ∧ Named s t target)

@[inline] def Scope.target (s : Scope) (expected : Option Ty) (t : Token) : Target :=
  match s.tag? expected t with
  | some (ty,i) => .alternative ty i
  | none => s.declared t

theorem selected_iff (s : Scope) (expect : Option Ty) (t : Token) (x : Target) :
    s.target expect t = x ↔ Selects s expect t x := by
  unfold Selects Scope.target
  cases found : s.tag? expect t with
  | some pair =>
    obtain ⟨ty,i⟩ := pair
    obtain ⟨et,hit⟩ := (tag_iff ..).mp found
    constructor
    · intro eq; exact .inl ⟨ty,i,et,hit,eq.symm⟩
    · rintro (⟨u,j,e,l,rfl⟩ | ⟨none,_⟩)
      · have other := (tag_iff s expect t u j).mpr ⟨e,l⟩
        rw [found] at other
        cases other; rfl
      · exact (none ty i et hit).elim
  | none =>
    have missing (ty i) (e : expect = some ty) : ¬First s.env t ty i := by
      intro hit
      have other := (tag_iff s expect t ty i).mpr ⟨e,hit⟩
      rw [found] at other
      cases other
    constructor
    · intro eq; exact .inr ⟨missing,(declared_iff ..).mp eq⟩
    · rintro (⟨ty,i,e,l,_⟩ | ⟨_,named⟩)
      · exact (missing ty i e l).elim
      · exact (declared_iff ..).mpr named

@[inline] def Scope.select (s : Scope) (expected : Option Ty) (t : Token) :
    { x // Selects s expected t x } :=
  ⟨s.target expected t, (selected_iff ..).mp rfl⟩

/-- The same cell represents every numeric binder occurrence in one call.
    A fixed scalar parameter or result gets its own explicit contract. -/
@[inline] def slot [Monad m] (allocate : Option Ty → m Var) (binder : Var) : Option Ty → m Var
  | none => pure binder
  | some t => allocate (some t)

def instanceArgument (request : TemplateCall) : Solve Ty :=
  known request.site request.variable "unresolved numeric template argument; add a concrete context"

end Vive.Surface.Elaboration.Calls
