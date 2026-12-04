-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Receipt

/-! The observable trace of a solver transition records
    the ordered demands and how its source sites change.
    Interpreting the recorded cells in a later model
    composes over sequential solver actions. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

def marks (q : Problem) (σ : Assignment) : Marks :=
  ⟨Finalization.sites q.exprs σ,Finalization.locals q.bindings σ,q.stored⟩

def operands (ds : List Demand) := ds.map Demand.operand
def tape (q : Problem) (σ : Assignment) := operands (demands σ q.constraints.toList)

structure Wrote (q z : Problem) (σ : Assignment) (p : Receipt) : Prop where
  tape : Occurrences.tape z σ = Occurrences.tape q σ ++ p.operands
  marks : Occurrences.marks z σ = p.write (Occurrences.marks q σ)

theorem Wrote.refl (q : Problem) (σ : Assignment) : Wrote q q σ skip := ⟨by simp [skip],rfl⟩

theorem Wrote.then (h : Wrote q z σ p) (k : Wrote z v σ r) : Wrote q v σ (p ++ r) :=
  ⟨by rw [k.tape,h.tape,List.append_assoc,needs],by rw [k.marks,h.marks]; rfl⟩

theorem Wrote.enter (h : Wrote q z σ skip) (k : Wrote z v σ p) : Wrote q v σ p := by simpa using h.then k

theorem Wrote.leave (h : Wrote q z σ p) (k : Wrote z v σ skip) : Wrote q v σ p := by simpa using h.then k

theorem Wrote.operands (h : Wrote q z σ p) (count : z.constraints.toList = q.constraints.toList ++ cs) :
    p.operands = Occurrences.operands (demands σ cs) := by
  have eq := h.tape
  simp only [Occurrences.tape,Occurrences.operands,demands,count,List.map_append] at eq
  exact List.append_cancel_left eq.symm

def Quiet (q z : Problem) := ∀ σ, Wrote q z σ skip

theorem Quiet.fixed (same : z.constraints = q.constraints) (sites : z.exprs = q.exprs)
    (locals : z.bindings = q.bindings) (stored_ : z.stored = q.stored) : Quiet q z := by
  intro σ
  exact ⟨by simp [tape,same,skip],by simp [marks,sites,locals,stored_,skip]⟩

theorem Quiet.then (h : Quiet q z) (k : Quiet z v) : Quiet q v := fun σ => (h σ).enter (k σ)

instance : Std.Refl Quiet := ⟨fun q σ => .refl q σ⟩
instance : Trans Quiet Quiet Quiet := ⟨Quiet.then⟩

end ViveProofs.Inference.Bodies.Occurrences
