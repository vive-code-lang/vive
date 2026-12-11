-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Lexical.Public
import ViveProofs.Inference.Templates.Lexical.Read
import ViveProofs.Inference.Templates.Gather

/-! The template table obtained from resolved sources is accepted
    exactly when the signatures are legal and all entries have the
    required lexical derivations and explicit ordinary callees. -/

namespace ViveProofs.Inference.Templates.Lexical

open Vive.Surface Vive.Surface.Elaboration

open Elaboration.Templates (Locals Definitions)
open ViveProofs.Surface.Rewrite (bind_ok pure_ok)
open Elaboration.Templates (definitions verify checkCallee)

/-- The lexical scanner yields a name for each ordinary or template
    call. An ordinary helper used directly needs explicit inputs. -/
def Explicit (defs : Definitions) (ts : Table) (key : String) :=
  key ∉ ts → ∀ fn, defs[key]? = some fn → ∀ p ∈ fn.params, p.type.isSome

def Eligible (env : TypeEnv) (defs : Definitions) (pub : Visible) (ts : Table) (t : NumericTemplate) :=
  (t.decl.name.text ∈ pub → Public env defs t) ∧
  ∃ deps, References env defs.contains t deps ∧ ∀ key ∈ deps, Explicit defs ts key

def Verified (env : TypeEnv) (defs : Definitions) (pub : Visible) (ts : Table) :=
  ∀ (key : String) t, ts[key]? = some t → Eligible env defs pub ts t

def WellFormed (src : Array Input) (env : TypeEnv) (pub : Visible) :=
  LegalGroup src env pub ∧ Verified env (definitions src) pub (schemes env src)

theorem callee_iff (defs : Definitions) (ts : Table) (t : NumericTemplate) (key : String) :
    checkCallee defs ts t key = .ok () ↔ Explicit defs ts key := by
  unfold checkCallee Explicit
  by_cases h : key ∈ ts
  · simp [← Std.HashMap.mem_iff_contains,h,pure,Except.pure]
  simp only [← Std.HashMap.mem_iff_contains,h,↓reduceIte,not_false_eq_true,true_implies]
  cases defs[key]? <;> simp [pure,Except.pure,failAt,Bind.bind,Except.bind,Array.mem_iff_getElem,Option.isSome_iff_ne_none]
  exact ⟨fun all p i hi eq => eq ▸ all i hi,fun all i hi => all _ i hi rfl⟩

theorem verify_iff (env : TypeEnv) (defs : Definitions) (pub : Visible) (ts : Table) (t : NumericTemplate) :
    verify env defs pub ts t = .ok () ↔ Eligible env defs pub ts t := by
  unfold verify Eligible
  have each (xs) := visit_rule (xs := xs) (fun name _ => callee_iff defs ts t name)
  unfold visit at each
  have scan : (do for name in (← Elaboration.Templates.calls env t defs.contains) do
                    checkCallee defs ts t name) = .ok () ↔
      ∃ deps, References env defs.contains t deps ∧ ∀ key ∈ deps, Explicit defs ts key := by
    rw [bind_ok]
    simp only [calls_iff,each]
  by_cases h : t.decl.name.text ∈ pub <;> simp only [← Std.HashSet.mem_iff_contains, h, ↓reduceIte,
    unit_bind, pure_ok, preflight_iff, scan, true_implies, false_implies]

private theorem allSchemes (ts : Table) (check : NumericTemplate → Except String Unit) :
    forIn ts () (fun (_,t) _ => do check t; pure (ForInStep.yield ())) = .ok () ↔
      ∀ (key : String) t, ts[key]? = some t → check t = .ok () := by
  let action := fun (p : String × NumericTemplate) => check p.2
  have each := visit_iff ts.toList.toArray action
  unfold visit at each
  rw [Traversal.forIn_sequence,List.toList_toArray,← Traversal.list_sequence] at each
  rw [Std.HashMap.forIn_eq_forIn_toList]
  change forIn ts.toList () (fun p _ => action p >>= fun _ => pure (ForInStep.yield ())) = .ok () ↔ _
  rw [each]
  simp [Std.HashMap.mem_toList_iff_getElem?_eq_some,action]

theorem collect_iff (src : Array Input) (env : TypeEnv) (pub : Visible) (ts : Table) :
    Elaboration.Templates.collect src env pub = .ok ts ↔ WellFormed src env pub ∧ ts = schemes env src := by
  unfold Elaboration.Templates.collect
  rw [bind_ok]
  simp only [headers_iff,unit_bind,pure_ok,allSchemes,verify_iff]
  constructor
  · rintro ⟨_,⟨legal,rfl⟩,legalBody,rfl⟩
    exact ⟨⟨legal,legalBody⟩,rfl⟩
  · rintro ⟨⟨legal,legalBody⟩,rfl⟩
    exact ⟨_,⟨legal,rfl⟩,legalBody,rfl⟩

end ViveProofs.Inference.Templates.Lexical
