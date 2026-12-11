-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Authority
import ViveProofs.Packages.Reselection

/-! The least host authority needed to promote an existing source worker
    follows from its call closure and recursive storage requirements. -/
namespace ViveProofs.Packages.Reselection
open Vive.Core Vive.Compiler.Package
open Instances (Needed concrete)

variable {wanted : List String}

/-- A grant actually required by a transitively selected source worker:
    its host provider, assembly origin, inherited linked-object authority
    or a storage allocator used by its slot representation. -/
def Requires (p : Checked) (roots : List String) (grant : String) :=
  ∃ n q, Needed p (roots.map concrete) (concrete n) ∧ p.procedure n = .ok q ∧ Grants.Direct p q grant

private theorem direct {k p : Checked} (same : k.records = p.records) (q : CheckedProc) :
    Grants.Direct k q n ↔ Grants.Direct p q n := by unfold Grants.Direct; rw [same]

theorem requires_iff {p : Checked} (ran : p.specializeRoots roots = .ok (g,[])) :
    Requires p roots grant ↔ ∃ q ∈ g.procs, Grants.Direct g q grant := by
  have rs : g.records = p.records := (KeyLower.sourceGraph_workers (search ran)).1
  constructor
  · rintro ⟨n,q,need,found,use_⟩
    cases Instances.procedure_name found
    exact ⟨q,(original ran).mpr ⟨need,found⟩,(direct rs q).mpr use_⟩
  · rintro ⟨q,m,use_⟩
    obtain ⟨need,found⟩ := (original ran).mp m
    exact ⟨_,q,need,found,(direct rs q).mp use_⟩

theorem reads_iff (h : NativeWorkers.Basis p roots trust archive w g providers) (plain : w.named = []) :
    n ∈ w.reads ↔ Needed p (roots.map concrete) (concrete n) := by
  rw [h.reads_iff]
  refine ⟨?_,fun need => ⟨_,need,rfl⟩⟩
  rintro ⟨⟨n,ts⟩,need,rfl⟩
  have selected := h.selected
  rw [plain] at selected
  have empty : ts = [] := (ready selected need).1
  cases empty
  exact need

/-- An archive or executable can request any list of names in the read
    set of a reused source graph. The precise condition for success is
    authorization of the providers and allocators in the new closure. -/
theorem prepare_iff (ran : Workers.prepare p roots trusted archive = .ok w) (plain : w.named = [])
    (subset : wanted ⊆ w.reads) :
    (∃ v, Workers.prepare p wanted trust saved = .ok v) ↔ ∀ grant, Requires p wanted grant → grant ∈ trust := by
  obtain ⟨g,_,basis⟩ := NativeWorkers.basis ran
  have selected := basis.selected
  rw [plain] at selected
  obtain ⟨k,hit,e,sub⟩ := project selected (fun _ m => (reads_iff basis plain).mp (subset m))
  have eq : k.records = g.records := by rw [e]
  rw [NativeWorkers.prepare_iff,hit]
  simp [and_assoc]
  rw [Authority.grants_iff basis.authorized eq sub]
  simp only [requires_iff hit]
  constructor
  · rintro h _ ⟨q,m,d⟩
    exact h q m _ d
  · exact fun h q m n d => h n ⟨q,m,d⟩

theorem retained (ran : Workers.prepare p roots trust archive = .ok w) (plain : w.named = [])
    (subset : wanted ⊆ w.reads) (hit : Workers.prepare p wanted grants saved = .ok v) :
    v.named = [] ∧ v.reads ⊆ w.reads := by
  obtain ⟨g,_,basis⟩ := NativeWorkers.basis ran
  have selected := basis.selected
  rw [plain] at selected
  obtain ⟨k,keep,_,sub⟩ := project selected (fun _ m => (reads_iff basis plain).mp (subset m))
  obtain ⟨_,_,next⟩ := NativeWorkers.basis hit
  have empty : v.named = [] := (Prod.mk.inj (Except.ok.inj (next.selected.symm.trans keep))).2
  refine ⟨empty,fun {n} m => ?_⟩
  have need := (reads_iff next empty).mp m
  obtain ⟨_,q,found,_⟩ := ready keep need
  change p.procedure n = .ok q at found
  cases Instances.procedure_name found
  exact (reads_iff basis plain).mpr ((original selected).mp (sub ((original keep).mpr ⟨need,found⟩))).1

theorem prepare (ran : Workers.prepare p roots trusted archive = .ok w) (plain : w.named = [])
    (subset : wanted ⊆ w.reads) (enough : trusted ⊆ trust) (saved) :
    ∃ v, Workers.prepare p wanted trust saved = .ok v ∧ v.named = [] ∧ v.reads ⊆ w.reads := by
  obtain ⟨g,_,basis⟩ := NativeWorkers.basis ran
  have selected := basis.selected
  rw [plain] at selected
  obtain ⟨k,hit,eq,sub⟩ := project selected (fun _ m => (reads_iff basis plain).mp (subset m))
  have allowed : ∀ grant, Requires p wanted grant → grant ∈ trust := by
    intro n req
    obtain ⟨q,m,uses⟩ := (requires_iff hit).mp req
    exact enough (Grants.Direct.trusted basis.authorized (sub m) ((direct (by rw [eq]) q).mp uses))
  obtain ⟨v,new⟩ := (prepare_iff ran plain subset).mpr allowed
  exact ⟨v,new,retained ran plain subset new⟩

theorem requires_union : Requires p (left ++ right) n ↔ Requires p left n ∨ Requires p right n := by
  simp only [Requires,List.map_append,Instances.needed_append,or_and_right,exists_or]

/-- One can select concrete roots by their read-set anchors in the
    published plan. The direct lexical criteria above characterize
    precisely the worker admission phase of the new request. -/
theorem anchored {req : LinkRequest} (ran : req.compile units = .ok out) (plain : out.specialized = false) :
    ∃ p, link units = .ok p ∧ ∀ roots, roots ⊆ out.reads → ∀ trust saved,
      ((∃ v, Workers.prepare p roots trust saved = .ok v) ↔ ∀ n, Requires p roots n → n ∈ trust) ∧
        (∀ v, Workers.prepare p roots trust saved = .ok v → v.named = [] ∧ v.reads ⊆ out.reads) := by
  obtain ⟨p,l,_,_,linked,cert⟩ := Plans.compiled ran
  have prepared := cert.layout.prepared
  have reuse_ : l.workers.named = [] := by simpa [cert.units.specialized] using plain
  rw [cert.units.sources]
  exact ⟨p,linked,fun _ sub _ _ => ⟨prepare_iff prepared reuse_ sub,fun _ hit => retained prepared reuse_ sub hit⟩⟩

/-- For an unnumbered link the required grant list is the union
    of the lexical grants of the source instances reachable from its
    roots. This condition is independent of object placement. -/
theorem compiled {req : LinkRequest} (ran : req.compile units = .ok out) (plain : out.specialized = false) :
    ∃ p, link units = .ok p ∧ ∀ trust other, ({req with trusted := trust} : LinkRequest).compile units = .ok other ↔
      other = out ∧ ∀ n, Requires p (rootsFor req.selection req.exports) n → n ∈ trust := by
  obtain ⟨p,l,_,_,linked,cert⟩ := Plans.compiled ran
  have empty : l.workers.named = [] := by simpa [cert.units.specialized] using plain
  obtain ⟨g,_,basis⟩ := cert.layout.sources
  have reused := basis.selected
  rw [empty] at reused
  obtain ⟨p',w,old,ready,retry⟩ := Authority.compiled ran
  cases Except.ok.inj (old.symm.trans linked)
  cases Except.ok.inj (ready.symm.trans cert.layout.prepared)
  refine ⟨p,linked,fun trust other => ?_⟩
  rw [retry,basis.renamed]
  simp only [Authority.renamed,requires_iff (roots:=rootsFor req.selection req.exports) reused]
  exact Iff.rfl

end ViveProofs.Packages.Reselection
