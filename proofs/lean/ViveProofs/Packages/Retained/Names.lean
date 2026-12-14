-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Plan
import ViveProofs.Packages.Reselection.Portion
import ViveProofs.Packages.Publication
import Vive.Core.Disposal.Issued

/-! Publication adds fresh symbols for selected generic instances.
    Worker placement in a reused graph preserves the identity of
    every concrete source declaration. -/
namespace ViveProofs.Packages.Retained
open Vive.Core Vive.Compiler.Package
open Inputs (Distinct)

variable {instances visits : List ProcInstance} {sources origins : List Proc}

theorem names (prepared : AdmissionInstances.prepare p instances sources = .ok (s,visits,origins)) :
    s.procs.map (·.decl.name) = p.procs.map (·.decl.name) ++ (AdmissionInstances.nameInstances p instances).map Prod.snd := by
  unfold AdmissionInstances.prepare at prepared
  dsimp only at prepared
  split at prepared
  · rename_i empty_
    cases prepared
    simp [List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp empty_).1]
  simp only [pure_bind] at prepared
  obtain ⟨more,ran,done⟩ := Result.bind_ok prepared
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Except.ok.inj done)
  simp only [List.map_append,List.map_map]
  have := Disposal.view_names ran
  simp only [List.unzip_fst,List.map_map]
  exact congrArg (p.procs.map (·.decl.name) ++ ·) this

theorem augmented (d : Distinct p) (prepared : AdmissionInstances.prepare p instances sources = .ok (s,visits,origins)) :
    Distinct s := by
  obtain ⟨un,apart⟩ := Disposal.nameInstances_symbols p instances
  rw [Distinct,names prepared]
  exact List.pairwise_append.mpr ⟨d,un,fun _ m y fresh eq => apart y fresh (eq ▸ m)⟩

theorem publication (d : Distinct p) (ran : publicationGraph p = .ok s) : Distinct s := by
  rcases publication_cases ran with rfl | ⟨_,_,_,run⟩
  · exact d
  · exact augmented d run

theorem linked (h : link units = .ok p) : Distinct p := by
  obtain ⟨eq,unique⟩ := link_exact h
  rwa [Distinct,eq]

private theorem distinct {xs : List α} {f : α → β} {g : α → γ} (h : (xs.map f).Nodup)
    (lift : ∀ a ∈ xs, ∀ b ∈ xs, g a = g b → f a = f b) : (xs.map g).Nodup := by
  apply List.pairwise_map.mpr
  have yes := List.pairwise_iff_getElem.mp (List.pairwise_map.mp h)
  apply List.pairwise_iff_getElem.mpr
  exact fun i j a b lt eq => yes i j a b lt (lift _ (List.getElem_mem a) _ (List.getElem_mem b) eq)

theorem worker_names (b : NativeWorkers.Basis p ns grants pub w g prov) (plain : w.named = []) : Distinct w.graph := by
  have un := b.inventory.distinct
  rw [plain] at un
  change (g.procs.map (fun q => Instances.concrete q.decl.name)).Nodup at un
  rw [Distinct,b.renamed,WorkerIndex.rename,List.map_map]
  apply distinct un
  intro a ma q mq eq
  have same := Reselection.exclusive b plain a ma q mq eq
  rw [same]

theorem plain_names (h : Plans.Certificate p es trust config out l ws hs)
    (plain : out.specialized = false) : Distinct l.workers.graph := by
  obtain ⟨_,_,b⟩ := h.layout.sources
  exact worker_names b (by simpa [h.units.specialized] using plain)

end ViveProofs.Packages.Retained
