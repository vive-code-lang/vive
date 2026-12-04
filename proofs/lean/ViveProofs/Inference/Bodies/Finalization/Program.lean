-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Finalization.All
import ViveProofs.Inference.Bodies.Finalization.Policy
import ViveProofs.Inference.Bodies.Checking.Models

/-! In an ordinary monomorphic group, the checks after
    the shared closure complete exactly when every body
    has a unique type chart and permits its constants. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)
open ViveProofs.Surface.Rewrite (bind_ok)
open Inference.Templates (Input)
open Setup (Computes)
open Output (emitAll noInstances)
open Elaboration.Templates (checkPure)

def plan (src : Array Input) (env : TypeEnv) := Headers.specification (workList src) env {}
def Profile (src : Array Input) (env : TypeEnv) (replacements := true) :=
  Monomorphic src ∧ Checking.Profile (plan src env) (workList src) replacements

variable {src : Array Input} {env : TypeEnv} {pub ext : Std.HashSet String}

private theorem stages_iff (h : Monomorphic src) :
    checkPrepared src env ext pub = .ok out ↔
      ∃ c fs ids z, prepare (workList src) env ext {} = .ok c ∧
        Parser.Reads (solveGroup src (workList src) {} pub) c.problem (fs,ids) z ∧
        checkPure (assemble env fs).types fs ids = .ok () ∧ out = assemble env fs := by
  unfold checkPrepared
  constructor
  · intro ok
    obtain ⟨ts,collect,ok⟩ := bind_ok.mp ok
    cases Except.ok.inj (collect.symm.trans h.collected)
    obtain ⟨c,prep,ok⟩ := bind_ok.mp ok
    obtain ⟨⟨⟨fs,ids⟩,z⟩,sol,ok⟩ := bind_ok.mp ok
    obtain ⟨_,pur,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    obtain ⟨ns,exp,ok⟩ := bind_ok.mp ok
    cases Except.ok.inj (exp.symm.trans (exported_empty ..))
    exact ⟨c,fs,ids,z,prep,Parser.finish_iff.mp sol,pur,(Except.ok.inj ok).symm⟩
  · rintro ⟨c,fs,ids,z,prep,sol,pur,rfl⟩
    apply bind_ok.mpr; refine ⟨_,h.collected,?_⟩
    apply bind_ok.mpr; refine ⟨c,prep,?_⟩
    apply bind_ok.mpr; refine ⟨_,Parser.finish_iff.mpr sol,?_⟩
    apply bind_ok.mpr; refine ⟨_,pur,?_⟩
    apply bind_ok.mpr; refine ⟨_,public_pure ..,?_⟩
    apply bind_ok.mpr; exact ⟨_,exported_empty ..,rfl⟩

theorem prepared_from (mono : Monomorphic src) (queue : Output.NoRequests (workList src) env {}) :
    checkPrepared src env ext pub = .ok out ↔
      ∃ rows q fs z, Computes (workList src) env ext {} rows q ∧ Parser.Reads (emitAll {} rows) q fs z ∧ out = assemble env fs := by
  rw [stages_iff mono]
  constructor
  · rintro ⟨c,fs,ids,z,prep,run,_,rfl⟩
    rw [Output.group_pass,reads_bind] at run
    obtain ⟨_,u,inp,run⟩ := run
    obtain ⟨rs,q,build,done_⟩ := (reads_bind ..).mp run
    have comp : Computes (workList src) env ext {} rs q := ⟨c,u,prep,inp,build⟩
    exact ⟨rs,q,fs,z,comp,((Output.publish_iff (queue comp)).mp done_).2.1,rfl⟩
  · rintro ⟨rs,q,fs,z,comp,em,rfl⟩
    have empty := queue comp
    obtain ⟨c,u,prep,inp,build⟩ := comp
    refine ⟨c,fs,noInstances,z,prep,?_,local_pure no_instances _ fs,rfl⟩
    rw [Output.group_pass,reads_bind]
    refine ⟨(),u,inp,(reads_bind ..).mpr ⟨rs,q,build,?_⟩⟩
    exact (Output.publish_iff empty).mpr ⟨demanded,em,rfl⟩

theorem program_from (mono : Monomorphic src) (queue : Output.NoRequests (workList src) env {}) :
    (∃ out, checkPrepared src env ext pub = .ok out) ↔
      ∃ rs q, Computes (workList src) env ext {} rs q ∧ Enough q rs := by
  simp only [prepared_from mono queue]
  constructor
  · rintro ⟨_,rs,q,fs,z,comp,read_,_⟩
    exact ⟨rs,q,comp,(enough_iff (shared comp) rs {}).mp ⟨fs,z,read_⟩⟩
  · rintro ⟨rs,q,comp,h⟩
    obtain ⟨fs,z,read_⟩ := (enough_iff (shared comp) rs {}).mpr h
    exact ⟨_,rs,q,fs,z,comp,read_,rfl⟩

theorem prepared (form : Profile src env r) :
    checkPrepared src env ext pub = .ok out ↔
      ∃ rows q fs z, Computes (workList src) env ext {} rows q ∧ Parser.Reads (emitAll {} rows) q fs z ∧ out = assemble env fs :=
  prepared_from form.1 (fun h => (Checking.produced form.2.plain h).evidence.empty)

theorem program_iff (form : Profile src env r) :
    (∃ out, checkPrepared src env ext pub = .ok out) ↔
      ∃ rs q, Computes (workList src) env ext {} rs q ∧ Enough q rs :=
  program_from form.1 (fun h => (Checking.produced form.2.plain h).evidence.empty)

end ViveProofs.Inference.Bodies.Finalization
