-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Low.Expression
import ViveProofs.Renderer.Words.DivisionProgress

/-! Operand snapshots preserve the reached input values. Each assignment
    converts to the corresponding local's width after the division. -/
namespace ViveProofs.Renderer.Low.Division
open Vive.Core Reference Native Reference.Machine
open WordDemand (Mask project stored project_set)
open Vive.C.Scalar
open Renderer.Workers
open Renderer.Words.Division
open ScalarC.Workers (binding)
open ScalarC.Low (Output)
variable {q : CheckedProc} {w : Worker} {addr : Address} {store : Store} {slots : Slots} {mask : Mask}

private theorem stores (live : Aligned w addr store slots) (out : Output mask w i) (n : UInt64) :
    Stores addr store (binding w i) n (stored mask i n) := by
  intro v hit
  have kind : v.ty = ScalarC.Low.ty mask i := by simpa [Output,hit] using out
  exact ⟨live.allocated hit,kind.symm ▸ convert mask i n⟩

private theorem saved (live : Aligned w addr store (project mask slots)) (sep : Distinct w addr) (out : Output mask w i)
    (n : UInt64) : Aligned w addr (save store addr (binding w i) (stored mask i n)) (project mask (slots.set! i (some (.word n)))) := by
  rw [project_set]
  cases hit : binding w i with
  | none =>
    have ok : ScalarC.Workers.Division.IsWord (binding w i) := by simp [ScalarC.Workers.Division.IsWord,hit]
    rw [←hit]
    exact aligned_save live sep ok _
  | some v =>
    have kind : v.ty = ScalarC.Low.ty mask i := by simpa [Output,hit] using out
    exact live.put sep hit (kind.symm ▸ fits mask i n) (payload ..)

theorem step {words : StoredWord.Plan q} (cert : WordDemand.Certificate q plan)
    (typed : Typing.WellTyped graph root notes) (ready : Ready graph root notes q pc slots)
    (site : q.code[pc]? = some (.step (.divmod i j x y) yes no))
    (visit : Vive.Analysis.Visit (RawStep q policy) start pc slots)
    (rule : ScalarC.Low.Division words pc cert.mask w pcs i j x y yes no block)
    (fetch : w.fetch (Vive.C.label pc) = some block) (sep : Distinct w addr) (live : Aligned w addr store (project cert.mask slots)) :
    ∃ out, advance graph policy ⟨q,pc,slots⟩ [] m = .ok out ∧ Prepared graph root notes out ∧
      RelatedBy (project cert.mask) q w pcs addr m out (w.step addr ⟨Vive.C.label pc,store⟩) := by
  obtain ⟨lx,ry,qout,rout,okPC,failPC,width,spec⟩ := rule
  generalize ScalarC.Workers.Division.snapshot32 block = small at width spec
  obtain ⟨l,lhs,spec⟩ := Option.bind_eq_some.mp spec
  obtain ⟨r,rhs,eq⟩ := Option.bind_eq_some.mp spec
  cases Option.some.inj eq
  have reads := ready.reads typed site
  have both : Words.Uses (point notes q pc).frame x y := by cases x <;> cases y <;> exact reads.1
  obtain ⟨a,xa⟩ := readable live lx (fun i eq => ready.supplied i (both i (by simp [Words.ids,eq])))
  obtain ⟨b,yb⟩ := readable live ry (fun i eq => ready.supplied i (both i (by simp [Words.ids,eq])))
  obtain ⟨x',y'⟩ := pair_inputs cert visit site rfl xa yb
  have h := compatible yb
  have ran := worker_store (ok:=Vive.C.label yes) (fail:=Vive.C.label no)
    (limits (words.upper_on_visit visit) width xa yb) (stores live qout (a/b)) (stores live rout (a%b))
    h (fun _ => wide live lx lhs x') (fun _ => wide live ry rhs y')
  refine ⟨_,advance_div site xa yb,?_⟩
  simp only [Worker.step,fetch,ran,storedEffect]
  by_cases zero : b = 0
  · simp only [if_pos zero]
    exact ⟨ready.next typed site (.refusal (refusal (zero ▸ yb))) ready.supplied,.next (failPC (fun known => h.2 known zero)) live⟩
  simp only [if_neg zero]
  exact ⟨ready.next typed site .success (supplied ready.supplied),
    .next (okPC (fun always => zero (h.1 always))) (saved (saved live sep qout (a/b)) sep rout (a%b))⟩

end ViveProofs.Renderer.Low.Division
