-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Prototypes.Bodies
import ViveProofs.Inference.Templates.Original

/-! No ground prototype occupies a returned row at the physical
    name of a claimed source implementation. This holds through
    forwarding, inference, specialization and effect publication. -/
namespace ViveProofs.Effects.Package.Prototypes
open Vive.Surface Vive.Surface.Package
open Inference.Persistence (original_of_name)
open Std (HashMap)

theorem forward (batch : Physical.Batch s headers xs ds st ys) (body : Bare (Resolve.forwardedDecl st d)) :
    Resolve.forwardedDecl st d = d := by
  cases hit : st.resolved[d.name.text]? with
  | none => simp [Resolve.forwardedDecl,hit]
  | some fn =>
    have resolved := batch.memo.1 _ _ hit
    have key_ : d.name.text ∈ st.resolved := by simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,hit]
    obtain ⟨f,t,bs,val,source_⟩ := batch.memoized_iff.mp key_
    obtain ⟨_,_,_,_,calls_⟩ := resolved.immediate val source_
    simp [Bare,Resolve.forwardedDecl,hit,calls_] at body

theorem unexpanded (run : resolveForwards xs s headers = .ok ys) (at_ : Physical.Present ys path d) (bare : Bare d) :
    Physical.Present xs path d := by
  by_cases quiet : Forwarding.requests xs = #[]
  · rw [Physical.empty quiet] at run; cases run; exact at_
  obtain ⟨_,_,step⟩ := (Physical.nonempty_iff quiet).mp run
  obtain ⟨u,unit,decl⟩ := at_
  rw [step.installed] at unit
  obtain ⟨⟨p,w⟩,mem,shape⟩ := Array.mem_map.mp unit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj shape
  obtain ⟨v,loc,rfl⟩ := Array.mem_map.mp decl
  rw [forward step bare]
  exact ⟨w,mem,loc⟩

theorem authored_function (checked : Admits units ext pub m) (mem : f ∈ m.functions) (id_ : Inference.Persistence.Original f.decl.name.text) :
    ∃ path fn, Physical.Present units path f.decl ∧ f.decl.value = .function fn := by
  obtain ⟨_,_,_,pass,effects,_,view⟩ := checked
  obtain ⟨g,seen,equal⟩ := ((admitted_bodies effects).trans view.bodies).symm.member mem
  obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp seen
  have form := (body_fields equal).1
  rw [←form] at id_ ⊢
  obtain ⟨w,at_,_,from_⟩ := Inference.Templates.checkPrepared_original pass hit id_
  obtain ⟨⟨p,u⟩,here,_,item,fn,decl,_,rfl⟩ := (Generation.work_iff ..).mp (Array.mem_of_getElem? at_)
  rw [from_]
  exact ⟨p,fn,⟨u,here,item⟩,decl⟩

theorem authored_row (checked : Admits units ext pub m) (mem : f ∈ m.functions) (id_ : Inference.Persistence.Original f.decl.name.text) :
    ∃ path, Physical.Present units path f.decl := by
  obtain ⟨path,_,src,_⟩ := authored_function checked mem id_
  exact ⟨path,src⟩

theorem original_key (sym : Claims.Symbol m file name k) : Inference.Persistence.Original k := by
  rcases sym with rfl|rfl <;> exact original_of_name (Preparation.physical_dollar_free _)

def Protected (m : CheckedModule) (k : String) := ∀ row ∈ m.functions, row.decl.name.text = k → ¬ Bare row.decl

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem implementation (cap : Manifest.Captured o pkg ordinary specs docs trace i) (pass : Preparation.Run i provider retain deps t out)
    (claim_ : Claims.Implements i c) :
    ∃ p d, t.checked.pipeline = some p ∧ Claims.Issued i t.imported.env deps c d ∧ Protected p.checked d.name.text := by
  obtain ⟨d,loc,issue_⟩ := Claims.issued pass.localUnits claim_
  have active : t.sources.sources ≠ #[] := by rintro empty; simp [Physical.Present,empty] at loc
  obtain ⟨units,p,run,pipe,_⟩ := pass.active active
  obtain ⟨_,_,_,_,_,_,defines⟩ := claim_
  have member_ := original_key (issue_.symbol cap.lexical defines)
  refine ⟨p,d,pipe,issue_,?_⟩
  intro row mem name bare
  have orig : Inference.Persistence.Original row.decl.name.text := name.symm ▸ member_
  obtain ⟨_,source_⟩ := authored_row run.admits mem orig
  exact protected_key cap pass loc (unexpanded run.forwards source_ bare) name bare

end ViveProofs.Effects.Package.Prototypes
