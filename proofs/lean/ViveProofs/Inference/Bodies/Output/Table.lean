-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Output.Signatures
import ViveProofs.Inference.Persistence.Table
import ViveProofs.Effects.Source

/-! Combining the inferred contracts with the inherited signatures
    gives the unique table that types the group. It is exactly
    the table in the result of the production elaborator. -/
namespace ViveProofs.Inference.Bodies.Output
open Vive.Surface Vive.Surface.Elaboration Unification

open Inference.Templates (schema)
open Group (Whole)
open Setup (Environments incoming)

def ofEnv (env : TypeEnv) : World :=
  { locals := fun _ => none
    procedures := fun k => env.signatures[k]?.map signature
    introduced := fun _ => false
    indices := fun _ => false
    depth := 0 }

def Typing (s : Headers.Schema) (work : Array Work) (answer : Setup.Answer) := Whole (Environments s answer) s.env none work.toList

theorem inhabited (h : Setup.Admissible s work answer) : ∃ w, Typing s work answer w := by
  obtain ⟨ds,⟨⟨w,hw,pass⟩,_⟩,_⟩ := h
  exact ⟨w,Group.whole_iff.mpr ⟨hw,ds,pass⟩⟩

theorem count (h : Group.Parameters w ns ts out) : ns.length = ts.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem interpreted (h : Contracts work (Setup.Required s work answer) fs) (mem : f ∈ fs)
    (world_ : Typing s work answer w) : w.procedures f.decl.name.text = some (returned f) := by
  obtain ⟨a,src,loc⟩ := h.aligned.original mem
  have key := location_key loc
  obtain ⟨_,p,xs,found,_,_,ns,_⟩ := world_.2 a (Array.mem_toList.mpr src)
  rw [←key] at found
  have labels := h.labels a src f mem key
  have length : p.inputs.length = (returned f).inputs.length := by
    simp [returned,←count ns,←labels]
  apply positional found length
  intro i t value
  exact (Setup.required_iff s work).mp ((h.positions f mem i t).mp value) w world_

theorem loaded (ok : checkPrepared units env ext pub = .ok out)
    (h : Aligned (workList units) out.functions) (mem : f ∈ out.functions) :
    (ofEnv out.types).procedures f.decl.name.text = some (returned f) := by
  obtain ⟨w,hit,eq⟩ := h.original mem
  have val := ((Effects.Generation.work_iff units w).mp hit).function
  have decl := (Prod.mk.inj eq).2
  rw [←decl] at val
  obtain ⟨sig,read,params,res⟩ := Persistence.checkPrepared_listed ok mem val
  simp [ofEnv,read,signature,returned,params,res]

theorem absent (h : Aligned work out.functions) (no : Headers.authored work.toList key = none) : Effects.Absent out key := by
  intro f hit eq
  obtain ⟨w,mem,n⟩ := h.original hit
  have name := (location_key n).symm.trans eq
  exact (List.find?_eq_none.mp no) w (by simpa using mem) (by simp [name])

theorem assemble_world (ok : checkPrepared units env ext pub = .ok out) (inc : Includes (schema units env) answer)
    (rows : Aligned (workList units) out.functions)
    (whole : Environments (schema units env) answer w)
    (value : ∀ f ∈ out.functions, w.procedures f.decl.name.text = some (returned f)) : w = ofEnv out.types := by
  let s := schema units env
  have plan : s.plans = Headers.planned (workList units) env := rfl
  obtain ⟨ρ,family,rfl⟩ := whole
  have slots := respects inc family
  have table (k : String) : (incoming s.plans ρ).procedures k = (ofEnv out.types).procedures k := by
    cases src : Headers.authored (workList units).toList k with
    | some x =>
      have mem : x ∈ workList units := by simpa using List.mem_of_find?_eq_some src
      have eq : x.decl.name.text = k := by simpa using List.find?_some src
      obtain ⟨f,m,loc⟩ := rows.emitted mem
      rw [←eq,←location_key loc,value f m,loaded ok rows m]
    | none =>
      have old := Effects.incoming ok (absent rows src)
      have here : s.plans k = env.signatures[k]?.map Headers.imported := by simp [plan,Headers.planned,src]
      show _ = out.types.signatures[k]?.map signature
      rw [old]
      cases g : env.signatures[k]? with
      | none => simp [incoming,Headers.assignment,here,g]
      | some f =>
        rw [g] at here
        exact inherited here slots
  exact congrArg (fun ps => {ofEnv out.types with procedures := ps}) (funext table)

theorem assembled (ok : checkPrepared units env ext pub = .ok out) (inc : Includes (schema units env) answer)
    (record : Contracts (workList units) (Setup.Required (schema units env) (workList units) answer) out.functions)
    (whole : Typing (schema units env) (workList units) answer w) : w = ofEnv out.types :=
  assemble_world ok inc record.aligned whole.1 (fun _ m => interpreted record m whole)

structure Exact (s : Headers.Schema) (work : Array Work) (answer : Setup.Answer) (out : CheckedModule) : Prop where
  contracts : Principal s work answer out.functions
  table : ∀ w, Typing s work answer w ↔ w = ofEnv out.types

theorem exact_table (ok : checkPrepared units env ext pub = .ok out)
    (inc : Includes (schema units env) answer) (pub_ : Principal (schema units env) (workList units) answer out.functions) :
    Exact (schema units env) (workList units) answer out := by
  have all {w} (h : Typing (schema units env) (workList units) answer w) := assembled ok inc pub_.2 h
  obtain ⟨v,h⟩ := inhabited pub_.1
  rw [all h] at h
  exact ⟨pub_,fun _ => ⟨all,fun eq => eq.symm ▸ h⟩⟩

theorem unique (ok : checkPrepared units env ext pub = .ok out) (profile : Profile units env) :
    Exact (schema units env) (workList units) (proposed units env) out :=
  exact_table ok (fun _ _ h => .inl h) (principal ok profile)

end ViveProofs.Inference.Bodies.Output
