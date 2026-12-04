-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Output.Table

/-! The actual declarations, paths and parameter names of the
    returned module admit a lexical typing using its own
    procedure table and the type declarations supplied at entry. -/
namespace ViveProofs.Inference.Bodies.Output
open Vive.Surface Vive.Surface.Elaboration Unification

def Permitted (env : TypeEnv) (ds : List Demand) := ∀ x ∈ ds, Demand.permitted env x

theorem component (joint : Group.Joint env b w work ds) (admit : Permitted env ds) :
    ∀ f ∈ work, ∃ xs, Group.Procedure env b f w xs ∧ Permitted env xs := by
  induction joint with
  | nil => simp
  | next p j ih =>
    rw [List.forall_mem_cons]
    obtain ⟨first,rest⟩ := List.forall_mem_append.mp admit
    exact ⟨⟨_,p,first⟩,ih rest⟩

theorem Exact.joint (h : Exact s work answer out) :
    ∃ ds, Group.Joint s.env none (ofEnv out.types) work.toList ds ∧ Permitted s.env ds := by
  obtain ⟨ds,⟨⟨w,hw,pass⟩,_⟩,ok⟩ := h.contracts.1
  rw [(h.table w).mp (Group.whole_iff.mpr ⟨hw,ds,pass⟩)] at pass
  exact ⟨ds,pass,ok⟩

theorem Exact.member (h : Exact s work answer out) (mem : f ∈ out.functions) :
    (ofEnv out.types).procedures f.decl.name.text = some (returned f) :=
  interpreted h.contracts.2 mem ((h.table _).mpr rfl)

def Body (env : TypeEnv) (table : World) (f : CheckedFunction) :=
  ∃ fn xs, f.decl.value = .function fn ∧ fn.body = .statements xs ∧
    ∃ locals final ds, Group.Parameters table (f.params.toList.map Prod.fst) (f.params.toList.map Prod.snd) locals ∧
      Blocks.Block ⟨f.path,env,none,f.result⟩ locals xs.toList true final ds ∧ Permitted env ds

theorem Exact.body (h : Exact s (workList units) answer out) (mem : f ∈ out.functions) :
    Body s.env (ofEnv out.types) f := by
  obtain ⟨ds,pass,allowed⟩ := h.joint
  obtain ⟨a,here,loc⟩ := h.contracts.2.aligned.original mem
  have decl := ((Effects.Generation.work_iff ..).mp here).function
  have labels := h.contracts.2.labels _ here _ mem (location_key loc)
  obtain ⟨p,d⟩ := Prod.mk.inj loc
  obtain ⟨_,⟨sig,xs,read,form,locals,init,z,b⟩,uses⟩ := component pass allowed a (Array.mem_toList.mpr here)
  rw [←d,h.member mem] at read
  cases Option.some.inj read
  refine ⟨a.function,xs,d.symm ▸ decl,form,locals,z,_,?_,?_,uses⟩
  · rw [labels]; exact init
  · rw [p]; exact b

end ViveProofs.Inference.Bodies.Output
