-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Claims.Retention

/-! The pre-elaboration unit table contains no ground prototype
    at a source implementation's key. This includes supplemental
    frames, required numeric bodies and nominal type units. -/
namespace ViveProofs.Effects.Package.Prototypes
open Vive.Surface Vive.Surface.Package
open Vive.Core.Result (bind_ok)
open Std (HashMap)

def Bare (d : Decl) := ∃ fn, d.value = .function fn ∧ fn.typeParameters = #[] ∧ fn.body = .signature

private theorem signature (ok : resolvedBody ctx ps b = .ok .signature) : b = .signature := by
  cases b <;> try rfl
  all_goals
    simp only [resolvedBody] at ok
    repeat' obtain ⟨_,_,ok⟩ := bind_ok ok
    cases ok

private theorem shared {f : FunctionDecl} (flag : Bool) (n : Token)
    (body : (if (f.body matches .signature) && !flag then {f with body := .provider n #[]} else f).body = .signature) :
    f.body = .signature ∧ flag = true := by
  cases flag <;> cases eq : f.body <;> simp [eq] at body ⊢

private theorem base (ok : linkFunction ctx d f = .ok out) (found : Bare out) :
    f.body = .signature ∧ f.typeParameters = #[] ∧ d.name.text ∈ ctx.owner.members := by
  obtain ⟨g,form,params,body⟩ := found
  unfold linkFunction at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,made,ok⟩ := bind_ok ok
  cases ok
  cases DeclValue.function.inj form
  have link := Implementation.resolved_body made
  rw [body] at link
  obtain ⟨source,present⟩ := shared _ _ (signature link)
  have vars := (Implementation.resolved made).2.2
  simp only [present,Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte] at vars
  exact ⟨source,vars.symm.trans params,HashMap.mem_iff_contains.mpr present⟩

theorem original (pass : linkDeclaration ctx d = .ok out) (found : Bare out) : ∃ fn, Candidate ctx.owner d fn := by
  have ⟨g,form,_,body⟩ := found
  rcases Claims.original_function pass ⟨g,form⟩ with ⟨f,src⟩ | ⟨args,xs,impl⟩
  · obtain ⟨h,eq,params,run⟩ := Claims.select_function pass src
    obtain ⟨bnd,vars,member⟩ := base run found
    exact ⟨f,src,eq.symm.trans bnd,params.symm.trans vars,member⟩
  obtain ⟨_,_,link⟩ := Implementation.implements impl pass
  obtain ⟨_,_,val,_,_,read,rewritten⟩ := link.entry
  cases DeclValue.function.inj (form.symm.trans val)
  rw [body] at rewritten
  rw [signature rewritten] at read
  simp [Implementation.original?,impl] at read

theorem linked_unit (h : Preparation.FileRead i env deps file row) (member : d ∈ row.2.declarations) : ¬ Bare d := by
  intro forbidden
  obtain ⟨_,_,_,_,_,_,_,unit⟩ := h
  obtain ⟨src,mem,step⟩ := (Implementation.declarations unit).mem_right member
  obtain ⟨f,origin⟩ := original step forbidden
  rcases Array.mem_append.mp mem with raw|supplement
  · have kept := (mem_body.mp raw).2
    have cand := candidate_iff.mpr origin
    simp only [linkContext] at cand
    simp [keep,cand] at kept
  obtain ⟨item,got,rfl⟩ := Array.mem_map.mp supplement
  obtain ⟨fn,_,_,val,body⟩ := Claims.frame_imports item got
  cases DeclValue.function.inj (val.symm.trans origin.1)
  cases body.symm.trans origin.2.1

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem kept_units (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (mem : Physical.Present t.sources.sources path d) : ¬ Bare d := by
  obtain ⟨u,unit,decl⟩ := mem
  rcases Preparation.provenance run.localUnits unit with req | ⟨_,_,read⟩
  · obtain ⟨_,fn,_,order,val,body⟩ := Claims.required_unit cap run.required req
    simp [order] at decl
    subst d
    simp [Bare,val,body]
  exact linked_unit read decl

theorem protected_key (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (loc : Physical.Present t.sources.sources path src) (other : Physical.Present t.inputs file d) (eq : d.name.text = src.name.text) :
    ¬ Bare d := kept_units cap run (Claims.original loc other eq)

end ViveProofs.Effects.Package.Prototypes
