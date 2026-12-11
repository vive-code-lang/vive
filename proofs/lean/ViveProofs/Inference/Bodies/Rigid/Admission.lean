-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Rigid.Generated
import ViveProofs.Inference.Headers.Decide

/-! The whole rigid elaboration succeeds for an interval
    exactly when the written header and the lexical
    typing admit it. The published requirement is
    satisfiable precisely when some legal interval does. -/
namespace ViveProofs.Inference.Bodies.Rigid
open Vive.Surface Vive.Surface.Elaboration Unification

open Inference.Templates (plan)
open Inference.Package (Solved Opened SelfContained)
open Inference.Package.Intervals (check_iff_domain checkScheme_possible)
open Occurrences.Rows (Report)
open NumericRequirements (Legal)
open ViveProofs.Parser (reads_bind)

theorem witnessed (el : Explicit w t a) (form : Form a w) (legal : Legal d)
    (ok : Solved w a f req) (h : req.accepts d) :
    ∃ r, r.chart = Finalization.visible f ∧ Typed w t a r d := by
  obtain ⟨checker,out,prep,read,rfl⟩ := ok
  obtain ⟨row,z,start,last⟩ := (reads_bind ..).mp read
  let r : Report := ⟨Finalization.visible f,row.stored⟩
  exact ⟨r,rfl,(chosen_iff prep el form legal r).mp ⟨row,z,start,f,out,last,rfl,h⟩⟩

theorem realized (el : Explicit w t a) (form : Form a w) (legal : Legal d)
    (decl : Headers.LegalHeaders #[w] {} {}) (checked : Typed w t a r d) :
    ∃ f req, Solved w a f req ∧ req.accepts d ∧ r.chart = Finalization.visible f := by
  obtain ⟨checker,prep⟩ := (Headers.prepare_iff #[w] {} {} {}).mpr decl
  obtain ⟨row,z,start,f,out,last,eq,h⟩ := (chosen_iff prep el form legal _).mpr checked
  exact ⟨f,_,⟨checker,out,prep,(reads_bind ..).mpr ⟨row,z,start,last⟩,rfl⟩,h,congrArg Report.chart eq⟩

def Profile (path : String) (src : ParsedModule) (t : NumericTemplate) :=
  ∀ w a, Opened path src t w a → Form a w

def Judgment (path : String) (src : ParsedModule) (decl : Decl) (fn : FunctionDecl) (b : Token)
    (r : Report) (d : NumericDomain) :=
  let t := plan {} path decl fn b
  SelfContained path decl fn b ∧ ∃ w, Opened path src t w t.rigid ∧ Headers.LegalHeaders #[w] {} {} ∧ Typed w t t.rigid r d

def At (path : String) (src : ParsedModule) (decl : Decl) (fn : FunctionDecl) (b : Token) (d : NumericDomain) :=
  ∃ r, Judgment path src decl fn b r d

theorem Judgment.unique (p : Judgment path src decl fn b r d) (q : Judgment path src decl fn b s e) : s = r := by
  obtain ⟨_,w,h,_,p⟩ := p
  obtain ⟨_,v,k,_,q⟩ := q
  obtain rfl := (Prod.mk.inj (h.unique k)).1
  exact p.unique q

variable {path : String} {src : ParsedModule} {decl : Decl} {fn : FunctionDecl} {b : Token}
variable (header : Inference.Package.Contract decl fn b) (one : src.declarations = #[decl])
variable (fragment : Profile path src (plan {} path decl fn b))
include header one fragment

theorem domain_iff (legal : Legal d) :
    (∃ req, checkScheme path src decl = .ok req ∧ req.accepts d) ↔ At path src decl fn b d := by
  constructor
  · rintro ⟨req,check,fit⟩
    obtain ⟨self,⟨w,a,f,op,read⟩,_⟩ := (check_iff_domain header one path req).mp check
    obtain rfl := op.1
    obtain ⟨r,_,s⟩ := witnessed (opened header op) (fragment _ _ op) legal read fit
    obtain ⟨checker,_,prep,_⟩ := read
    exact ⟨r,self,w,op,(Headers.prepare_iff #[w] {} {} {}).mp ⟨checker,prep⟩,s⟩
  · rintro ⟨r,self,w,op,valid_,s⟩
    obtain ⟨f,req,ok,fit,_⟩ := realized (opened header op) (fragment _ _ op) legal valid_ s
    exact ⟨req,(check_iff_domain header one path req).mpr ⟨self,⟨w,_,f,op,ok⟩,⟨d,legal,fit⟩⟩,fit⟩

theorem checkScheme_iff : (∃ req, checkScheme path src decl = .ok req) ↔ ∃ d, Legal d ∧ At path src decl fn b d := by
  constructor
  · rintro ⟨req,check⟩
    obtain ⟨d,legal,fit⟩ := checkScheme_possible check
    exact ⟨d,legal,(domain_iff header one fragment legal).mp ⟨req,check,fit⟩⟩
  · rintro ⟨d,legal,h⟩
    obtain ⟨req,check,_⟩ := (domain_iff header one fragment legal).mpr h
    exact ⟨req,check⟩

theorem domains (ok : checkScheme path src decl = .ok req) (legal : Legal d) :
    req.accepts d ↔ At path src decl fn b d := by
  rw [←domain_iff header one fragment legal,ok]
  simp

theorem checked (ok : checkScheme path src decl = .ok req) :
    ∃ r, ∀ d, Legal d → (req.accepts d ↔ Judgment path src decl fn b r d) := by
  obtain ⟨v,leg,chosen⟩ := checkScheme_possible ok
  obtain ⟨r,source⟩ := (domains header one fragment ok leg).mp chosen
  refine ⟨r,fun d legal => ?_⟩
  rw [domains header one fragment ok legal]
  constructor
  · rintro ⟨s,h⟩
    exact source.unique h ▸ h
  · exact fun h => ⟨r,h⟩

end ViveProofs.Inference.Bodies.Rigid
