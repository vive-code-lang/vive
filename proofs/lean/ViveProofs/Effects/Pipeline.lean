-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend
import ViveProofs.Effects.Agreement

/-! Connecting the effect theorem to Surface's ordinary module-admission path. -/
namespace ViveProofs.Effects
open Vive.Surface Vive.Surface.Effects

private def row (f : CheckedFunction) := (bodyView f, f.effects)

def typeView (env : TypeEnv) := {env with residentInputs := {}}

/-- The pipeline may annotate resident sites after effect admission.
    It retains the declared bounds, resolved callees and inferred effects. -/
structure Same (initial final : CheckedModule) : Prop where
  types : typeView initial.types = typeView final.types
  rows : initial.functions.map row = final.functions.map row
  schemes : initial.numericSchemes = final.numericSchemes

theorem Same.signatures (h : Same a b) : a.types.signatures = b.types.signatures := by
  have eq := congrArg TypeEnv.signatures h.1
  exact eq

theorem Same.refl (m : CheckedModule) : Same m m := ⟨rfl,rfl,rfl⟩
theorem Same.trans (h : Same a b) (j : Same b c) : Same a c := ⟨h.types.trans j.types,h.rows.trans j.rows,h.schemes.trans j.schemes⟩

theorem Same.member (h : Same a b) (mem : f ∈ b.functions) :
    ∃ g ∈ a.functions, bodyView g = bodyView f ∧ g.effects = f.effects := by
  have present : row f ∈ a.functions.map row := by
    rw [h.2]
    exact Array.mem_map.mpr ⟨f,mem,rfl⟩
  obtain ⟨g,seen,eq⟩ := Array.mem_map.mp present
  exact ⟨g,seen,Prod.mk.inj eq⟩

theorem Same.bodies (h : Same a b) : SameBodies a b := by
  have eq := congrArg (Array.map Prod.fst) h.2
  simp only [Array.map_map] at eq
  exact eq

open Vive.Core.Result (bind_ok)

private theorem guarded {cond : Bool} {a : Except String Unit} {k : Unit → Except String α}
    (ok : (if cond then a >>= k else pure () >>= k) = .ok out) : k () = .ok out := by
  split at ok
  · obtain ⟨_,_,result⟩ := bind_ok ok
    exact result
  · exact ok

private theorem resolved (ok : Ownership.Signatures.resolved m = .ok out) : Same m out := by
  unfold Ownership.Signatures.resolved at ok
  obtain ⟨_,_,eq⟩ := bind_ok ok
  cases Except.ok.inj eq
  exact ⟨rfl,rfl,rfl⟩

def Starts (units : Array (String × ParsedModule)) (imports : TypeEnv) (provider : Option Provider.Catalog)
    (ext : Names) (params : Array (String × String × Array ParamDecl)) (e : TypeEnv) :=
  ∃ headers env plans, Elaboration.environment units imports = .ok headers ∧
    Provider.prepareModule units headers provider ext = .ok (env,plans) ∧ Ownership.Signatures.imported env params = .ok e

def AdmitsFrom (units : Array (String × ParsedModule)) (externals exports : Names) (env : TypeEnv) (out : CheckedModule) :=
  ∃ raw checked, Elaboration.checkPrepared units env externals exports = .ok raw ∧
    check raw exports = .ok checked ∧ Concurrency.validate checked = .ok () ∧ Same checked out

def Admits (units : Array (String × ParsedModule)) (externals exports : Names) (out : CheckedModule) :=
  ∃ env, AdmitsFrom units externals exports env out

/-- The individual checks and the source of the final type environment. -/
structure Phases (units : Array (String × ParsedModule)) (ext pub : Names) (env : TypeEnv)
    (raw marked out : CheckedModule) : Prop where
  prepared : Elaboration.checkPrepared units env ext pub = .ok raw
  checked : check raw pub = .ok marked
  workers : Concurrency.validate marked = .ok ()
  same : Same marked out
  owners : out = marked ∨ ∃ m, Ownership.Signatures.resolved marked = .ok m ∧ out.types = m.types

theorem Phases.admits (h : Phases units ext pub env raw marked out) : AdmitsFrom units ext pub env out :=
  ⟨raw,marked,h.prepared,h.checked,h.workers,h.same⟩

theorem pipeline_phases (ok : Pipeline.checkUnits units imports provider pub ext one refusal params = .ok p) :
    ∃ e raw marked, Starts units imports provider ext params e ∧ Phases units ext pub e raw marked p.checked := by
  unfold Pipeline.checkUnits at ok
  obtain ⟨headers,start,ok⟩ := bind_ok ok
  have ok := guarded ok
  obtain ⟨⟨env,providers⟩,loaded,ok⟩ := bind_ok ok
  obtain ⟨e,anns,ok⟩ := bind_ok ok
  obtain ⟨raw,made,ok⟩ := bind_ok ok
  obtain ⟨after,done,ok⟩ := bind_ok ok
  obtain ⟨_,validation,ok⟩ := bind_ok ok
  refine ⟨e,raw,after,⟨headers,env,providers,start,loaded,anns⟩,?_⟩
  dsimp only at ok
  split at ok
  · obtain ⟨state,res,ok⟩ := bind_ok ok
    obtain ⟨_,_,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    refine ⟨made,done,validation,?_,.inr ⟨_,res,rfl⟩⟩
    apply (resolved res).trans
    refine ⟨rfl,?_,rfl⟩
    simp only [Array.map_map]
    rfl
  · cases Except.ok.inj ok
    exact ⟨made,done,validation,Same.refl after,.inl rfl⟩

theorem pipeline_reads (ok : Pipeline.checkUnits units imports provider pub ext one refusal params = .ok p) :
    ∃ e, Starts units imports provider ext params e ∧ AdmitsFrom units ext pub e p.checked := by
  obtain ⟨env,_,_,start,phases⟩ := pipeline_phases ok
  exact ⟨env,start,phases.admits⟩

theorem pipeline (ok : Pipeline.checkUnits units imports provider pub ext one refusal params = .ok p) :
    Admits units ext pub p.checked := by
  obtain ⟨env,_,rest⟩ := pipeline_reads ok
  exact ⟨env,rest⟩

/-- For each final function there is an original checked body with the
    same declaration and calls. The reported effect is the exact one
    inferred for that name in the original graph. -/
theorem Admits.function (h : Admits units ext pub out) (found : f ∈ out.functions) :
    ∃ env m g, Elaboration.checkPrepared units env ext pub = .ok m ∧
      g ∈ m.functions ∧ g.decl = f.decl ∧ g.calls = f.calls ∧
      ("spawn" ∈ f.effects ↔ Required m f.decl.name.text) ∧ Authorized m pub := by
  obtain ⟨env,m,after,made,ok,_,same⟩ := h
  obtain ⟨body,seen,eq,effect⟩ := same.member found
  obtain ⟨decl,calls⟩ := body_fields eq
  have exact_ := functions ok seen
  obtain ⟨valid,result⟩ := check_success.mp ok
  rw [result] at seen
  obtain ⟨g,member,hg⟩ := Array.mem_map.mp seen
  rw [effect,decl] at exact_
  refine ⟨env,m,g,made,member,?_,?_,exact_,valid⟩
  · rw [←decl,←hg]
    unfold reported
    split <;> rfl
  · rw [←calls,←hg]
    unfold reported
    split <;> rfl

/-- Public or explicitly annotated functions publish exactly the authored
    spawn bound. Only unannotated private helpers can gain it by inference. -/
theorem Admits.bound (h : Admits units ext pub out) (member : f ∈ out.functions)
    (b : Bounded pub f) : "spawn" ∈ f.effects ↔ Declared f := by
  obtain ⟨env,m,g,_,seen,name,_,exact_,valid⟩ := h.function member
  have decl : Declared g ↔ Declared f := by simp [Declared,annotation,name]
  have bg : Bounded pub g := by simpa [Bounded,annotation,name] using b
  rw [exact_, ←name]
  exact (bounded (check_iff.mpr valid) seen bg).trans decl

end ViveProofs.Effects
