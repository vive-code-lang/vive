-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Rigid
import ViveProofs.Inference.Templates.Cells
import ViveProofs.Inference.Headers.Prepared

/-! Required definition admission combines the lexical contract with
    ordinary body inference at its rigid nominal. The checked result
    and each input recover the declared binder and fixed positions. -/

namespace ViveProofs.Inference.Package

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Parser (Reads reads_bind finish_iff)
open ViveProofs.Surface.Rewrite (bind_ok pure_ok)
open Templates (plan PublishedTypes)
open Persistence (query)

def Solved (w : Work) (a : Ty) (f : CheckedFunction) (r : NumericRequirements) :=
  ∃ checker z, prepare #[w] {} {} = .ok checker ∧
    Reads w.solveBody {checker.problem with binder? := some a} f z ∧ z.needs = r

def Accepted (path : String) (src : ParsedModule) (d : Decl) (fn : FunctionDecl) (b : Token) (r : NumericRequirements) :=
  SelfContained path d fn b ∧ r.possible ∧
    ∃ w a f, Opened path src (plan path d fn b) w a ∧ Solved w a f r

theorem Contract.check_iff (c : Contract d fn b) (one : src.declarations = #[d]) (path : String) (r : NumericRequirements) :
    checkScheme path src d = .ok r ↔ Accepted path src d fn b r := by
  unfold checkScheme Accepted
  constructor
  · intro ok
    obtain ⟨⟨w,a⟩,work,ok⟩ := bind_ok.mp ok
    obtain ⟨checker,init,ok⟩ := bind_ok.mp ok
    obtain ⟨⟨f,z⟩,read,ok⟩ := bind_ok.mp ok
    obtain ⟨self,opened⟩ := (c.work_iff one path w a).mp work
    simp only at ok
    split at ok <;> cases ok
    exact ⟨self,by assumption,w,a,f,opened,checker,z,init,finish_iff.mp read,rfl⟩
  · rintro ⟨self,allowed,w,a,f,opened,checker,z,start,read,rfl⟩
    apply bind_ok.mpr
    refine ⟨(w,a),(c.work_iff one path w a).mpr ⟨self,opened⟩,?_⟩
    apply bind_ok.mpr; refine ⟨checker,start,?_⟩
    apply bind_ok.mpr; refine ⟨(f,z),finish_iff.mpr read,?_⟩
    simp [allowed,pure,Except.pure,Bind.bind,Except.bind]

private theorem prepared (start : prepare #[w] {} {} = .ok checker) (types : Templates.ClosedTypes {} t a w.function) :
    Templates.Contract checker.problem.store (Persistence.signature checker.problem w) t a := by
  let s := checker.problem.store
  obtain ⟨sig,hit,layout⟩ := Headers.prepared_row start (by simp [Headers.UniqueNames]) (w := w) (by simp)
  have eq : Persistence.signature checker.problem w = sig := by
    simp [Persistence.signature,Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_getD_default,
      Std.HashMap.getD_eq_getD_getElem?,hit]
  rw [eq]
  have read := (Headers.prepared start).catalog.frame.read
  have ins := types.inputs
  have out := types.output
  rw [← layout] at ins out
  constructor
  · unfold Templates.Cells Headers.vars
    simp only [List.map_map,Function.comp_def,query,read]
    simpa only [Headers.layout,List.map_map,Function.comp_def,Headers.describe] using ins
  · exact (read sig.result).trans out

theorem Opened.typed (h : Opened path src t w a) (checked : Solved w a f r) :
    f.decl = w.decl ∧ PublishedTypes t a f := by
  obtain ⟨g,val,types⟩ := h.2.1.2
  obtain rfl := DeclValue.function.inj (val.symm.trans h.2.2.2.1)
  obtain ⟨checker,z,start,run,_⟩ := checked
  have init := prepared start types
  let q := {checker.problem with binder? := some a}
  change Templates.Contract q.store (Persistence.signature q w) t a at init
  unfold Work.solveBody at run
  obtain ⟨row,_,first,run⟩ := (reads_bind ..).mp run
  obtain ⟨_,_,solve,finish⟩ := (reads_bind ..).mp run
  obtain ⟨_,_,_,body⟩ := Persistence.infer_input first
  have decl := (ViveProofs.Effects.Generation.finish_row finish).decl
  rw [Persistence.generate_source body] at decl
  have update := (((Persistence.infer_keeps _).success first).then (Persistence.solve_keeps.success solve)).then
    ((Persistence.finish_keeps _).success finish)
  have last := init.grow update.store
  have eq : Persistence.header z f = Persistence.signature q w := by
    unfold Persistence.header Persistence.signature
    rw [decl,update.signatures]
  exact ⟨decl,(eq.symm ▸ last).published (Persistence.finish_recorded finish)⟩

theorem Accepted.types (ok : Accepted path src d fn b r) :
    ∃ w f, let t := plan path d fn b
      Opened path src t w t.rigid ∧ Solved w t.rigid f r ∧ f.decl = w.decl ∧ PublishedTypes t t.rigid f := by
  obtain ⟨w,a,f,h,read⟩ := ok.2.2
  obtain rfl := h.1
  exact ⟨w,f,h,read,h.typed read⟩

end ViveProofs.Inference.Package
