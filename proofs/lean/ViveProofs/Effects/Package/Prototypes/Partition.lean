-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Prototypes.Selection

/-! The declaration pass visits each source declaration once. It
    retains body declarations and queues prototypes for comparison
    against the finished signature, in their respective source orders. -/
namespace ViveProofs.Effects.Package.Prototypes
open Vive.Surface Vive.Surface.Package
open Prototype (candidate?)
open LocalUnits (record Definitions)
open Vive.Core.Result (bind_ok)

def Valid (m : Interface) (p : String) (ds : List Decl) := ∀ d ∈ ds, ∀ f, Candidate m d f → ∃ sig, declaredMember p d f = .ok sig

structure Partition (m : Interface) (path : String) (base : Definitions) (ds : List Decl) (out : Definitions) : Prop where
  bodies : out.declarations.toList = base.declarations.toList ++ ds.filter (keep m)
  prototypes : out.prototypes.toList = base.prototypes.toList ++ ds.filterMap (signature? m path)
  typed : Valid m path ds

private theorem same (eq : candidate? m d = none) (rows : out.declarations = base.declarations.push d)
    (queue : out.prototypes = base.prototypes) : Partition m p base [d] out := by
  refine ⟨by simp [rows,keep,eq], by simp [queue,signature?,eq],?_⟩
  intro x mem f h
  cases List.mem_singleton.mp mem
  rw [candidate_iff.mpr h] at eq
  cases eq

theorem one (pass : record m p start d = .ok out) : Partition m p start [d] out := by
  unfold record at pass
  cases ans : candidate? m d <;> simp only [ans,pure_bind] at pass
  · repeat' first
      | split at pass
      | contradiction
      | obtain ⟨_,_,pass⟩ := bind_ok pass
      | (cases pass; exact same ans rfl rfl)
  obtain ⟨sig,read,pass⟩ := bind_ok pass
  cases pass
  refine ⟨by simp [keep,ans],by simp [signature?,ans,read,Except.toOption],?_⟩
  intro src hit f h
  cases List.mem_singleton.mp hit
  cases Option.some.inj (ans.symm.trans (candidate_iff.mpr h))
  exact ⟨sig,read⟩

private theorem Partition.append (p : Partition m path a xs mid) (q : Partition m path mid ys b) :
    Partition m path a (xs ++ ys) b := by
  refine ⟨by simp [q.bodies,p.bodies],by simp [q.prototypes,p.prototypes],?_⟩
  intro d mem
  exact (List.mem_append.mp mem).elim (p.typed d) (q.typed d)

theorem partition {ds : Array Decl} (pass : ds.foldlM (record m path) start = .ok out) : Partition m path start ds.toList out := by
  rw [←Array.foldlM_toList] at pass
  generalize ds.toList = xs at *
  induction xs generalizing start with
  | nil => cases pass; exact ⟨by simp,by simp,by simp [Valid]⟩
  | cons x xs ih =>
    obtain ⟨_,step,pass⟩ := bind_ok pass
    exact (one step).append (ih pass)

theorem body_order (run : (u : ParsedModule).declarations.foldlM (record m path) start = .ok out)
    (empty : start.declarations = #[]) : out.declarations = (bodies m u).declarations := by
  have eq := (partition run).bodies
  simp [empty] at eq
  exact Array.toList_inj.mp (by simpa [bodies] using eq)

end ViveProofs.Effects.Package.Prototypes
