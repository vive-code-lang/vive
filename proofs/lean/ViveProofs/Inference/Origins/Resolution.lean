-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Authored
import ViveProofs.Effects.Link.Bodies
import ViveProofs.Effects.Origins

/-! Import resolution preserves the origin of every visible binding edge of a function. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open Vive.Core.Result (bind_ok)
open ViveProofs.Surface

def Edge (d : Decl) (k : Key) (t : Token) :=
  k.1 ≠ 0 ∧ t.toSite.key ≠ d.name.toSite.key ∧ ∃ f, d.value = .function f ∧ Source (written f) f k t

theorem Authored.edge (h : Authored us fn) (hit : fn.origins[k]? = some t) (loc : k.1 ≠ 0)
    (binder : t.toSite.key ≠ fn.decl.name.toSite.key) :
    ∃ u ∈ us, ∃ d ∈ u.2.declarations, u.1 = fn.path ∧ d.name.toSite = fn.decl.name.toSite ∧ Edge d k t := by
  obtain ⟨u,mem,d,src,f,path,val,site,_,via⟩ := h
  rw [site] at binder
  exact ⟨u,mem,d,src,path.symm,site.symm,loc,binder,f,val,via k t hit⟩

def Quiet (e : Expr) := ∀ bs k t, Expression bs e k t → k.1 = 0
def Admissible (d : Decl) := ∀ f target args, d.value = .function f → f.body = .forwarding target args → ∀ a ∈ args, Quiet a.2

private def ForwardArgs (f g : FunctionDecl) :=
  ∀ t bs, g.body = .forwarding t bs → ∃ u, f.body = .forwarding u bs

private theorem parameter {p : ParamDecl} {h : TypeRef → Except String TypeRef}
    (ok : (do return {p with type := ← p.type.mapM h} :
    Except String ParamDecl) = .ok q) : p.name = q.name := by
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  rfl

private theorem route (read : Resolve.declaration ns owner_ d = .ok out) (shape : out.value = .function g) :
    ∃ f, d.value = .function f ∧ d.name.toSite = out.name.toSite ∧ From f g ∧ ForwardArgs f g := by
  obtain ⟨f,orig,_⟩ := Effects.Forward.renamed_annotation read shape
  refine ⟨f,orig,?_⟩
  unfold Resolve.declaration at read
  dsimp only at read
  rw [orig] at read
  dsimp only at read
  obtain ⟨ps,params,read⟩ := bind_ok read
  have names_ := param_names ((Rewrite.mapM_ok ..).mp params) (fun _ _ ok => parameter ok)
  cases body : f.body <;> rw [body] at read
  all_goals
    repeat' first
      | simp only [pure_bind] at read
      | obtain ⟨_,step,read⟩ := bind_ok read
      | split at read
      | contradiction
    all_goals
      cases Except.ok.inj read
      cases DeclValue.function.inj shape
      refine ⟨rfl,⟨names_,?_⟩,?_⟩
      · intro ys eq
        cases eq <;> exact ⟨_,_,body,Rewrite.block (by assumption)⟩
      · intro tgt bs eq
        cases eq <;> exact ⟨_,body⟩

theorem rename_edge (read : Effects.Symbols.rename g u d = .ok out) (hit : Edge out k t) :
    d.name.toSite = out.name.toSite ∧ Edge d k t := by
  unfold Effects.Symbols.rename at read
  dsimp only at read
  split at read
  · obtain ⟨loc,sep,v,shape,edge⟩ := hit
    obtain ⟨f,orig,site,back,_⟩ := route read shape
    exact ⟨site,loc,site.symm ▸ sep,f,orig,back.source edge⟩
  · cases Except.ok.inj read
    exact ⟨rfl,hit⟩

theorem rename_admissible (read : Effects.Symbols.rename g u d = .ok out) (ok : Admissible d) : Admissible out := by
  unfold Effects.Symbols.rename at read
  dsimp only at read
  split at read
  · intro f t bs decl args
    obtain ⟨_,orig,_,_,back⟩ := route read decl
    obtain ⟨_,body⟩ := back t bs args
    exact ok _ _ bs orig body
  · cases Except.ok.inj read
    exact ok

end ViveProofs.Inference.Origins
