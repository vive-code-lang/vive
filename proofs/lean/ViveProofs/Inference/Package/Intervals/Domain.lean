-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Intervals.Promises

/-! A recovered numeric contract represents exactly the legal
    intervals admitted by the solved operations and the literal
    and constant rules on the typed source body. Compatibility
    preserves those intervals across substitutions of a new body. -/

namespace ViveProofs.Inference.Package.Intervals

open Vive.Surface Vive.Surface.Elaboration

open NumericRequirements (Legal)
open Packages.Contracts (Canonical Widens implies_iff)
open ViveProofs.Effects.Generation (finish_row)
open Templates (plan PublishedTypes)
open Unification (Store Meaning)

/-- Inputs to the domain judgment obtained by rigid type checking. -/
structure TypedBody where
  checked : CheckedFunction
  binder : Ty
  stored : Std.HashSet Folding.Key
  uses : Checks
  facts : Meaning

def TypedBody.view (t : TypedBody) : Folding.View :=
  Folding.view ⟨t.checked.path,{},t.stored,t.checked.exprs,some t.binder,{}⟩

def TypedBody.body (t : TypedBody) : Array Stmt :=
  match t.checked.decl.value with | .function {body := .statements xs,..} => xs | _ => #[]

def TypedBody.operations (t : TypedBody) (d : NumericDomain) :=
  ∀ op ∈ t.uses, ∃ ty, (∀ σ, t.facts σ → σ op.2.subject.2 = ty) ∧ op.2.permits {} (some t.binder) d ty

def TypedBody.accepts (t : TypedBody) (d : NumericDomain) :=
  t.operations d ∧ (Folding.body t.view t.body).accepts d

def typedBody (a : Ty) (f : CheckedFunction) (row : Inferred) (q z : Problem) : TypedBody :=
  ⟨f,a,row.stored,q.constraints.toList,Model z.store⟩

namespace Trace
variable (h : Trace w a f r row q z sites out)

include h

theorem initial_types : q.env = {} := by
  obtain ⟨_,prep,gen⟩ := h.initial
  exact ((Persistence.infer_keeps _).success gen).env.trans (Headers.prepared prep).env

theorem procedure : f.decl = row.work.decl ∧ f.path = row.work.path := by
  obtain ⟨_,read,_⟩ := h.finish
  exact ⟨(finish_row read).decl,(finish_row read).path⟩

theorem scope : (typedBody a f row q z).view = Folding.view (context row z sites) := by
  have fold := (Folding.constants_out h.folded).view
  have same := congrArg Folding.View.sites fold
  have next := Persistence.solve_keeps.success h.operation
  have env := next.env.trans h.initial_types
  have binder := next.carries.binder.trans h.binder
  simp only [TypedBody.view,typedBody,context,Folding.view,env,binder,h.emitted,h.procedure.2]
  exact congrArg (Folding.View.mk _ _ _ _) same

theorem shape (ok : w.decl.value = .function w.function) : (typedBody a f row q z).body = block row := by
  simp only [typedBody,TypedBody.body,block,h.procedure.1,h.source,ok]
  cases w.function with | mk _ _ _ _ _ body _ => cases body <;> rfl

theorem operations (legal : Legal d) : z.needs.accepts d ↔ (typedBody a f row q z).operations d := by
  rw [h.required d legal]
  unfold Requirements Permits Use
  rw [h.initial_types,h.binder]
  rfl

theorem domains (ok : w.decl.value = .function w.function) (legal : Legal d) :
    r.accepts d ↔ (typedBody a f row q z).accepts d := by
  have eq := (Folding.constants_out h.folded).domains d legal
  change out.needs.accepts d ↔ z.needs.accepts d ∧ _ at eq
  rw [h.operations legal,←h.result,←h.scope,←h.shape ok] at eq
  exact eq

end Trace

def Produced (path : String) (src : ParsedModule) (decl : Decl) (r : NumericRequirements) (t : TypedBody) :=
  ∃ fn b w f row q z sites out, let scheme := plan {} path decl fn b
    Contract decl fn b ∧ SelfContained path decl fn b ∧ Opened path src scheme w scheme.rigid ∧
      Trace w scheme.rigid f r row q z sites out ∧ PublishedTypes scheme scheme.rigid f ∧
      t = typedBody scheme.rigid f row q z

theorem Produced.domains (h : Produced path src decl r t) (legal : Legal d) : r.accepts d ↔ t.accepts d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,w,trace,_,rfl⟩ := h
  exact trace.domains w.2.2.2.1 legal

theorem produced (c : Contract decl fn b) (ok : Accepted path src decl fn b r) :
    ∃ t, Produced path src decl r t := by
  obtain ⟨w,f,opened,read,_,types⟩ := ok.types
  obtain ⟨row,q,z,sites,out,rec_⟩ := trace read
  exact ⟨_,fn,b,w,f,row,q,z,sites,out,c,ok.1,opened,rec_,types,rfl⟩

theorem checkScheme_produced (header : Header src decl) (ok : checkScheme path src decl = .ok r) :
    ∃ t, Produced path src decl r t := by
  obtain ⟨_,one,fn,b,c⟩ := header
  exact produced c ((c.check_iff one path r).mp ok)

theorem checkScheme_domains (header : Header src decl) (ok : checkScheme path src decl = .ok r) :
    ∃ t, Produced path src decl r t ∧ ∀ d, Legal d → (r.accepts d ↔ t.accepts d) := by
  obtain ⟨t,source⟩ := checkScheme_produced header ok
  exact ⟨t,source,fun _ => source.domains⟩

theorem archive_produced (ok : Vive.Surface.Package.Interface.fromApi api = .ok m) {k : String}
    (hit : m.schemes[k]? = some payload) :
    ∃ decl t, decl.name.text = k ∧ Produced m.path payload.unit decl payload.requirements t := by
  obtain ⟨_,_,decl,name,defn⟩ := (Signatures.coherent ok).schemes k payload hit
  obtain ⟨t,prop⟩ := checkScheme_produced ((header_iff ..).mp defn.header) defn.checked
  exact ⟨decl,t,name,prop⟩

theorem archive_domains (ok : Vive.Surface.Package.Interface.fromApi api = .ok m) {k : String}
    (hit : m.schemes[k]? = some payload) :
    ∃ decl t, decl.name.text = k ∧ Produced m.path payload.unit decl payload.requirements t ∧
      ∀ d, Legal d → (payload.requirements.accepts d ↔ t.accepts d) := by
  obtain ⟨decl,t,name,h⟩ := archive_produced ok hit
  exact ⟨decl,t,name,h,fun _ => h.domains⟩

theorem body_widens (first : Produced path src decl req a) (second : Produced path' src' decl' now b) :
    Widens req now ↔ ∀ d, Legal d → a.accepts d → b.accepts d := by
  unfold Widens
  constructor
  · exact fun h d ok yes => (second.domains ok).mp (h d ok ((first.domains ok).mpr yes))
  · exact fun h d ok yes => (second.domains ok).mpr (h d ok ((first.domains ok).mp yes))

end ViveProofs.Inference.Package.Intervals
