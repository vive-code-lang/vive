-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Templates
import ViveProofs.Surface.Rewrite.Decision
import ViveProofs.Surface.Rewrite.Total

/-! Closing a numeric instance marks the binder’s type, call and bound
    references with their resolved numeric type. Other authored tokens
    keep their values. The lexical tree relation covers every
    statement, expression and pattern in the body. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Surface
open Rewrite (Optional Paired bind_ok pure_ok Possible)
open Elaboration.Templates (substitute instantiate)

def Replaces (binder : String) (arg : Ty) (t u : Token) :=
  (t.text = binder ∧ u = {t.toSite.token arg.spelling with role := .numeric, width := t.width}) ∨
    (t.text ≠ binder ∧ u = t)

theorem replaces_iff (binder : String) (arg : Ty) (t u : Token) :
    Replaces binder arg t u ↔ substitute binder arg t = u := by
  by_cases eq : t.text = binder <;> simp [Replaces, substitute, eq, Site.token] <;> exact eq_comm

def substitution (binder : String) (arg : Ty) : Rewrite.Policy where
  call := Replaces binder arg
  annotation := Replaces binder arg
  selector := fun owner field role =>
    (if (endpointHead? owner field).any (fun (name,label) => label.isNone && name.text == binder)
     then .endpoint arg.spelling else field.role) = role

theorem sites (binder : String) (arg : Ty) : Rewrite.Sites (substitution binder arg) := by
  rintro a b (⟨_,rfl⟩ | ⟨_,rfl⟩) <;> rfl

theorem implemented (binder : String) (arg : Ty) :
    Rewrite.Implements (Elaboration.Templates.rewrite binder arg) (substitution binder arg) := by
  constructor <;> simp [Elaboration.Templates.rewrite, substitution, replaces_iff, pure_ok]

/-- A bare bound of the binder follows the requested nominal type. -/
theorem bound_owner (binder : String) (arg : Ty) (root field : Token)
    (name : root.text = binder) (limit : field.text = "min" ∨ field.text = "max") :
    (Elaboration.Templates.rewrite binder arg).selector (.name root) field = .ok (.endpoint arg.spelling) := by
  rcases limit with left | right <;>
    simp [Elaboration.Templates.rewrite,endpointHead?,NumericMember.named?,pure_ok, *]

/-- A binder cannot capture a qualified domain with the same first name. -/
theorem qualified_owner (binder : String) (arg : Ty) (root label field : Token) :
    (Elaboration.Templates.rewrite binder arg).selector (.field (.name root) label) field = .ok field.role := by
  simp only [Elaboration.Templates.rewrite,endpointHead?]
  split <;> simp [pure_ok]

theorem total (binder : String) (arg : Ty) : Rewrite.Total (Elaboration.Templates.rewrite binder arg) :=
  ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩

def Reference (binder : String) (arg : Ty) : TypeRef → TypeRef → Prop
  | .named t, .named u => Replaces binder arg t u
  | .host t, .host u => t = u
  | .result a b, .result x y => Replaces binder arg a x ∧ Replaces binder arg b y
  | _, _ => False

theorem reference_iff (binder : String) (arg : Ty) (r s : TypeRef) :
    Reference binder arg r s ↔ Elaboration.Templates.typeRef binder arg r = s := by
  cases r <;> cases s <;> simp [Reference, Elaboration.Templates.typeRef, TypeRef.mapNamesM, replaces_iff]

theorem optional_iff (binder : String) (arg : Ty) (r s : Option TypeRef) :
    Optional (Reference binder arg) r s ↔ r.map (Elaboration.Templates.typeRef binder arg) = s := by
  cases r <;> cases s <;> simp [Optional, reference_iff]

def Retyped (binder : String) (arg : Ty) (p q : ParamDecl) :=
  p.name = q.name ∧ p.mode = q.mode ∧ p.origin = q.origin ∧ Optional (Reference binder arg) p.type q.type

private def retype (binder : String) (arg : Ty) (p : ParamDecl) :=
  {p with type := p.type.map (Elaboration.Templates.typeRef binder arg)}

private theorem retyped_iff (binder : String) (arg : Ty) (p q : ParamDecl) :
    Retyped binder arg p q ↔ retype binder arg p = q := by
  cases p
  cases q
  simp [Retyped, retype, optional_iff, and_comm, and_left_comm, and_assoc]

private theorem params_iff (binder : String) (arg : Ty) (ps qs : Array ParamDecl) :
    Paired (Retyped binder arg) ps qs ↔ ps.map (retype binder arg) = qs := by
  constructor
  · rintro ⟨size, xs⟩
    refine Array.ext (by simpa using size) ?_
    intro i a b
    rw [Array.getElem_map]
    exact (retyped_iff ..).mp (xs i (by simpa using a) b)
  · rintro rfl
    exact ⟨by simp, fun _ _ _ => (retyped_iff ..).mpr (Array.getElem_map ..).symm⟩

/-- Closing consumes the open binder, assigns a private name to the
    instance and retains the declaration's original source extents. -/
def closed (source : Decl) (key : String) (fn : FunctionDecl) (ps : Array ParamDecl)
    (ret : Option TypeRef) (body : Array Stmt) : Decl :=
  { source with
    isPublic := false
    name := {source.name with text := key}
    value := .function {fn with typeParameters := #[], params := ps, result := ret, body := .statements body} }

def Instance (t : NumericTemplate) (a : Ty) (key : String) (out : Decl) :=
  ∃ fn body, t.decl.value = .function fn ∧ fn.body = .statements body ∧
    ∃ ps ret stmts, Paired (Retyped t.binder.text a) fn.params ps ∧
      Optional (Reference t.binder.text a) fn.result ret ∧ Rewrite.Block (substitution t.binder.text a) body stmts ∧
      out = closed t.decl key fn ps ret stmts

theorem instantiate_iff (t : NumericTemplate) (arg : Ty) (key : String) (decl : Decl) :
    instantiate t arg key = .ok decl ↔ Instance t arg key decl := by
  unfold instantiate
  constructor
  · intro ok
    split at ok
    · rename_i fn shape
      split at ok
      · rename_i body form
        obtain ⟨stmts, rewritten, value⟩ := bind_ok.mp ok
        exact ⟨fn,body,shape,form,_,_,stmts,(params_iff ..).mpr rfl,(optional_iff ..).mpr rfl,
          (Rewrite.block_iff (implemented ..) ..).mp rewritten, (Except.ok.inj value).symm⟩
      · cases ok
    · cases ok
  · rintro ⟨fn,body,shape,form,ps,ret,stmts,params,output,lex,rfl⟩
    have steps := (Rewrite.block_iff (implemented ..) ..).mpr lex
    rw [← (params_iff ..).mp params, ← (optional_iff ..).mp output]
    simp only [shape, form, steps]
    rfl

theorem instantiate_possible (t : NumericTemplate) (arg : Ty) (key : String) :
    Possible (instantiate t arg key) ↔ ∃ fn body, t.decl.value = .function fn ∧ fn.body = .statements body := by
  constructor
  · rintro ⟨d, read⟩
    obtain ⟨fn,body,shape,form,_⟩ := (instantiate_iff ..).mp read
    exact ⟨fn,body,shape,form⟩
  · rintro ⟨fn,body,shape,form⟩
    simp only [instantiate, shape, form]
    exact Rewrite.possible_bind ((total ..).block body) (fun _ => Rewrite.possible_pure _)

end ViveProofs.Inference.Templates
