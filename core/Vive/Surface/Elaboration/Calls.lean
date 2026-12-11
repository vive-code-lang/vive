-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

def Scope.tag? (s : Scope) (expected : Option Ty) (t : Token) : Option (Ty × Nat) := do
  let ty ← expected
  let i ← (s.env.alternatives ty).findIdx? (·.1 == t.tagName)
  return (ty,i)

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

def Scope.numeric (s : Scope) (t : Ty) := (s.env.domain t).isSome || s.binder? == some t

@[inline] def Scope.declared (s : Scope) (t : Token) : Target :=
  let ty := s.env.asType t.text
  if s.env.isRecord ty then .record ty
  else if s.numeric ty then .conversion ty
  else match s.templates[t.text]? with
    | some d => .template d
    | none => match s.signatures[t.text]? with
      | some f => .procedure f
      | none => .unknown

/-- An ordinary name denotes its record, domain, template or procedure,
    in that priority. A declared type never resolves as a callable. -/
def Named (s : Scope) (t : Token) (target : Target) : Prop :=
  let ty := s.env.asType t.text
  let ordinary := s.env.isRecord ty = false ∧ s.numeric ty = false
  match target with
  | .alternative .. => False
  | .record r => s.env.isRecord ty ∧ ty = r
  | .conversion d => s.env.isRecord ty = false ∧ s.numeric ty ∧ ty = d
  | .template d => ordinary ∧ s.templates[t.text]? = some d
  | .procedure f => ordinary ∧ s.templates[t.text]? = none ∧ s.signatures[t.text]? = some f
  | .unknown => ordinary ∧ s.templates[t.text]? = none ∧ s.signatures[t.text]? = none

private theorem declared_iff (s : Scope) (t : Token) (target : Target) :
    s.declared t = target ↔ Named s t target := by
  cases rec_ : s.env.isRecord (s.env.asType t.text)
  · cases num : s.numeric (s.env.asType t.text)
    · cases tem : s.templates[t.text]? <;> cases sig : s.signatures[t.text]? <;>
        cases target <;> simp [Named,Scope.declared,rec_,num,tem,sig]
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
