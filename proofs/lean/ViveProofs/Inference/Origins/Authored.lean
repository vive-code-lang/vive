-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Rewriting
import ViveProofs.Inference.Origins.Lexical

/-! Template specialization preserves every lexical binding edge and its source coordinates in a selected input declaration. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Surface.Rewrite (Paired)
open ViveProofs.Effects.Generation (work_iff)

theorem param_names {r : ParamDecl → ParamDecl → Prop} (all : Paired r ps qs)
    (retain : ∀ a b, r a b → a.name = b.name) :
    ps.toList.map ParamDecl.name = qs.toList.map ParamDecl.name := by
  rw [←Array.toList_map,←Array.toList_map]
  congr 1
  apply Array.ext (by simpa using all.1)
  intro i l h
  simp only [Array.getElem_map]
  exact retain _ _ (all.2 i _ _)

theorem specialized (spec : Inference.Templates.Instance t arg n d) (val : d.value = .function fn) :
    ∃ raw, t.decl.value = .function raw ∧ From raw fn := by
  obtain ⟨raw,_,shape,form,_,_,_,params,_,stmts,rfl⟩ := spec
  cases DeclValue.function.inj val
  refine ⟨raw,shape,param_names params (fun _ _ p => p.1),?_⟩
  intro _ eq
  cases eq
  exact ⟨_,_,form,stmts⟩

theorem From.edges (h : From f g) (all : accounted (Source (written g) g) tab) :
    accounted (Source (written f) f) tab := fun k t hit => h.source (all k t hit)

def Authored (units : Array (String × ParsedModule)) (fn : CheckedFunction) :=
  ∃ u ∈ units, ∃ d ∈ u.2.declarations, ∃ f,
    fn.path = u.1 ∧ d.value = .function f ∧ fn.decl.name.toSite = d.name.toSite ∧
    (fn.decl = d ∨ ∃ template arg, template.decl = d ∧ Inference.Templates.Instance template arg fn.decl.name.text fn.decl) ∧
    accounted (Source (written f) f) fn.origins

theorem instance_site (spec : Inference.Templates.Instance t arg key d) : d.name.toSite = t.decl.name.toSite := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := spec
  rfl

private theorem scheme {key : String} (hit : (Inference.Templates.schemes env units)[key]? = some t) :
    ∃ u ∈ units, t.decl ∈ u.2.declarations ∧ t.path = u.1 := by
  obtain ⟨u,mem,d,src,_,get⟩ := Inference.Templates.source_of_scheme hit
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some.mp get
  exact ⟨u,mem,src,rfl⟩

private theorem author {w : Work} (reg : Registration (workList units) (Inference.Templates.schemes env units) w ps)
    (shape : fn.decl.value = .function w.function) (decl : fn.decl = w.decl) (path : fn.path = w.path)
    (edges : accounted (Source (written w.function) w.function) fn.origins) : Authored units fn := by
  cases reg with
  | ordinary mem _ =>
    obtain ⟨u,member,d,src,f,val,_,rfl⟩ := (work_iff ..).mp mem
    exact ⟨u,member,d,src,f,path,val,congrArg (·.name.toSite) decl,.inl decl,edges⟩
  | instance_ hit file spec =>
    obtain ⟨u,member,src,origin⟩ := scheme hit
    rw [←decl] at spec
    obtain ⟨f,val,via⟩ := specialized spec shape
    exact ⟨u,member,_,src,f,(path.trans file).trans origin,val,instance_site spec,.inr ⟨_,_,rfl,spec⟩,via.edges edges⟩

theorem Worker.authored (w : Worker units f) (unique : Headers.UniqueNames (workList units)) : Authored units f := by
  obtain ⟨g,_,reg⟩ := w
  have edges := g.edges
  rw [reg.own unique] at edges
  exact author reg g.shape g.decl g.path edges

theorem frontend_authored (docs : Effects.Link.Documents graph) (ok : Frontend.admit graph provider opts = .ok front)
    (member : f ∈ front.checked.functions) : Authored front.linked.units f :=
  (frontend_worker ok member).authored (frontend_unique docs ok)

end ViveProofs.Inference.Origins
