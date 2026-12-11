-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Guarded.Principal
import ViveProofs.Inference.Templates.Sources

/-! An emitted monomorphic contract preserves its declared
    parameter order and every specified position. When the
    discovery equations settle the entire header, the final
    contract is exactly the ground header of each typing. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Headers

def declaredNames (w : Work) := w.function.params.toList.map (·.name.text)

theorem checkPrepared_names (ok : checkPrepared units env ext pub = .ok out)
    (unique : Headers.UniqueNames (workList units)) (mem : w ∈ workList units)
    (orig : Original w.decl.name.text) (row : f ∈ out.functions) (key : f.decl.name.text = w.decl.name.text) :
    f.params.toList.map Prod.fst = declaredNames w := by
  obtain ⟨_,c,u,z,_,prep,read,later,records,_⟩ := prepared_rows ok
  obtain ⟨sig,hit,plan⟩ := Headers.prepared_row prep unique mem
  have keys := (privateInputs_keep _).success read
  have header_ : z.signatures[f.decl.name.text]? = some sig := by rw [key,later.source _ orig,keys.signatures,hit]
  have params := (records f (Array.mem_toList.mpr row)).params.names
  rw [header_name header_] at params
  have names := congrArg (fun p : Headers.Plan => p.inputs.map (·.1.text)) plan
  rw [←params]
  simpa [Headers.layout,Headers.source,Headers.describe,Headers.sourceParameter,declaredNames,
    List.map_map,Function.comp_def] using names

structure Authored (units : Array (String × ParsedModule)) (env : TypeEnv) (w : Work) (f : CheckedFunction) : Prop where
  decl : f.decl = w.decl
  path : f.path = w.path
  body : BodyResult env f
  params : f.params.toList.map Prod.fst = declaredNames w
  keeps : ∀ answer, Headers.Supplies (workList units) env (Inference.Templates.schemes env units) answer → Keeps answer f

theorem checkPrepared_authored (ok : checkPrepared units env ext pub = .ok out) (unique : Headers.UniqueNames (workList units))
    (mem : w ∈ workList units) (orig : Original w.decl.name.text) : ∃ f ∈ out.functions, Authored units env w f := by
  obtain ⟨f,member,same,path⟩ := checkPrepared_emitted ok mem
  have name : f.decl.name.text = w.decl.name.text := congrArg (·.name.text) same
  have source_ := name.symm ▸ orig
  exact ⟨f,member,same,path,checkPrepared_result ok member source_,checkPrepared_names ok unique mem orig member name,
    fun _ supply => checkPrepared_keeps ok (Inference.Templates.prepared_schemes ok).1 supply member source_⟩

abbrev inputs (units : Array (String × ParsedModule)) := Headers.declarations (workList units)

def answer (units : Array (String × ParsedModule)) (env : TypeEnv) :=
  Guarded.Principal (Inference.Templates.schema units env) (inputs units)

theorem Authored.guarded (h : Authored units env w f) (shape : Guarded.Recognized (Inference.Templates.schema units env) (inputs units) eqs)
    (compatible : Guarded.Compatible (Inference.Templates.schema units env) (inputs units) eqs) :
    Keeps (Guarded.Answer (Inference.Templates.schema units env) (inputs units) eqs) f :=
  h.keeps _ (shape.supplies compatible)

theorem Authored.principal (h : Authored units env w f) (model : Guarded.Covered (Inference.Templates.schema units env) (inputs units)) :
    Keeps (answer units env) f := h.keeps _ model.supplies

def Settled (units : Array (String × ParsedModule)) (env : TypeEnv) (w : Work) :=
  ∀ i ≤ w.function.params.size, ∃ t, answer units env (w.decl.name.text,i) t

def contract (f : CheckedFunction) : Headers.Ground := ⟨f.params.toList,f.result⟩

theorem Authored.exact (h : Authored units env w f) (model : Guarded.Covered (Inference.Templates.schema units env) (inputs units))
    (all : Settled units env w) (types : Guarded.WellTyped (Inference.Templates.schema units env) (inputs units) ρ) :
    contract f = Headers.ground ρ w.decl.name.text (Headers.source env w) := by
  have size : f.params.size = w.function.params.size := by simpa [declaredNames] using congrArg List.length h.params
  have supplied (i) (b : i ≤ w.function.params.size) : (positions f)[i]? = some (ρ (w.decl.name.text,i)) := by
    obtain ⟨t,ok⟩ := all i b
    have read := h.principal model i t (by rw [h.decl]; exact ok)
    have eq : ρ (w.decl.name.text,i) = t := by
      rcases ok with written|⟨_,_,fixed⟩
      · exact types.1 _ _ written
      · exact fixed ρ types
    rwa [eq]
  unfold contract Headers.ground Headers.source
  simp only [List.length_map,Array.length_toList]
  congr 1
  · apply List.ext_getElem
    · simp [size]
    · intro i l r
      have inside : i < f.params.size := l
      have typed := supplied i (by omega)
      unfold positions at typed
      rw [List.getElem?_append_left (by simp [inside])] at typed
      have name := congrArg (fun (ns : List String) => ns[i]?) h.params
      have right : i < w.function.params.size := size ▸ inside
      simp [inside,right,declaredNames] at name typed
      simpa [Headers.sourceParameter] using Prod.ext name typed
  · have result := supplied _ (Nat.le_refl _)
    simp [positions,←size] at result
    simpa [size] using result

end ViveProofs.Inference.Persistence
