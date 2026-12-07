-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Reselection.Ready
import ViveProofs.Packages.Reselection.Projection
import ViveProofs.Packages.Receipts

/-! VC-017/019. For an incremental request anchored in the previous
    read set, a selected host must have a source in the new closure.
    The required trust is the union of the grants of the new anchors. -/
namespace ViveProofs.Packages.Reselection
open Vive.Core Vive.Compiler.Package
open NativeWorkers (Basis)
open Instances (Needed concrete)

private theorem Callable.restrict (ok : Callable p xs) (inc : ∀ n ∈ ys, Needed p (xs.map concrete) (concrete n)) :
    Callable p ys := by
  have reaches {i} (r : Needed p (ys.map concrete) i) : Needed p (xs.map concrete) i := by
    induction r with
    | root m => obtain ⟨n,h,rfl⟩ := List.mem_map.mp m; exact inc n h
    | call _ step ih => exact .call ih step
  exact fun q m => ok q (reaches m)

private theorem hosts (sub : small ⊆ big) : hosted small es ⊆ hosted big es := by
  rintro n m
  obtain ⟨e,here,rfl⟩ := List.mem_map.mp m
  refine List.mem_map.mpr ⟨e,?_,rfl⟩
  simp only [List.mem_filter,Bool.and_eq_true,List.contains_iff_mem] at here ⊢
  exact ⟨here.1,here.2.1,sub here.2.2⟩

theorem Callable.reslice (b : Basis p roots trust pub w g prov) (plain : w.named = [])
    (old : Callable p (active roots w.reads es)) (sub : ns ⊆ w.reads) (reads : ys ⊆ w.reads) :
    Callable p (active ns ys es) := by
  cases all : es.all (·.host) <;> simp only [active,all,Bool.false_eq_true,↓reduceIte] at old ⊢
  · exact old.restrict (fun n m => .root (List.mem_map.mpr ⟨n,hosts reads m,rfl⟩))
  · exact old.restrict (fun _ m => (reads_iff b plain).mp (sub m))

def Demand (p : Checked) (es : List Export) (sel : Option Selection) (trust : List String) :=
  Visible p es sel ∧ ∀ k, Requires p (rootsFor sel es) k → k ∈ trust

variable (old : Layout.Derived l p es trust sums obj pub closed prior)
    (plain : l.workers.named = []) (mono : Resolution.Concrete p)
    (ns : rootsFor sel es ⊆ l.workers.reads)
include old plain mono ns

theorem preflight_iff :
    (∃ r, Placement.prepare p es grants externals connections archive standalone sel separate shareRows = .ok r) ↔ Demand p es sel grants := by
  obtain ⟨_,_,b⟩ := old.sources
  have needs := prepare_iff (trust := grants) (saved := archive) old.prepared plain ns
  constructor
  · rintro ⟨r,run⟩
    have d := Layout.derived run
    obtain ⟨_,_,c⟩ := d.sources
    have empty := (retained old.prepared plain ns d.prepared).1
    exact ⟨((host_admission c empty mono).mp d.hosts).1,needs.mp ⟨_,d.prepared⟩⟩
  · rintro ⟨seen,allow⟩
    obtain ⟨v,prep⟩ := needs.mpr allow
    obtain ⟨empty,within⟩ := retained old.prepared plain ns prep
    obtain ⟨_,_,c⟩ := NativeWorkers.basis prep
    apply (place_iff prep empty).mpr
    have policy := ((host_admission b plain mono).mp old.hosts).2
    exact (host_admission c empty mono).mpr ⟨seen,policy.reslice b plain ns within⟩

theorem preflight (seen : Visible p es sel) :
    ∃ r, Placement.prepare p es trust externals connections archive standalone sel separate shareRows = .ok r := by
  apply (preflight_iff old plain mono ns).mpr
  obtain ⟨_,ok,_⟩ := prepare old.prepared plain ns (fun {_} h => h) pub
  exact ⟨seen,(prepare_iff old.prepared plain ns).mp ⟨_,ok⟩⟩

omit old plain mono ns in
structure Subgraph (l r : Placement) : Prop where
  reused : r.workers.named = []
  contained : r.workers.reads ⊆ l.workers.reads
  packed : Projection l.workers r.workers

theorem subgraph (ran : Placement.prepare p es grants externals connections archive standalone sel separate shareRows = .ok r) : Subgraph l r := by
  obtain ⟨_,_,a⟩ := old.sources
  have d := Layout.derived ran
  obtain ⟨_,_,b⟩ := d.sources
  obtain ⟨empty,within⟩ := retained old.prepared plain ns d.prepared
  exact ⟨empty,within,projects a plain b empty mono within⟩

omit old plain mono ns in
/-- After linking ordinary source-built images, incremental placement
    succeeds exactly when each selected host is reachable and the
    supplied trust covers the grants reachable from the new anchors. -/
theorem incremental {req : LinkRequest} (history : Resolution.Grounded inputs units)
    (ran : req.compile units = .ok out) (reuse : out.specialized = false) :
    ∃ p l, link units = .ok p ∧ Receipts.before req units = .ok l ∧
      ∀ next : LinkRequest, next.exports = req.exports → rootsFor next.selection req.exports ⊆ out.reads →
        ((∃ r, Receipts.before next units = .ok r) ↔ Demand p req.exports next.selection next.trusted) ∧
        (∀ r, Receipts.before next units = .ok r → Subgraph l r) := by
  obtain ⟨p,linked,prep⟩ := Result.bind_ok ran
  obtain ⟨l,setup,done⟩ := Result.bind_ok prep
  obtain ⟨_,_,plan⟩ := Products.linked done
  have before : Receipts.before req units = .ok l := by rw [Receipts.before,linked]; exact setup
  have same := history.concrete linked
  have layout := Layout.derived setup
  have empty : l.workers.named = [] := by simpa [plan.specialized] using reuse
  refine ⟨p,l,linked,before,?_⟩
  intro next es inside
  rw [plan.sources] at inside
  simp only [Receipts.before,linked,es,bind,Except.bind]
  exact ⟨preflight_iff layout empty same inside,fun _ h => subgraph layout empty same inside h⟩

end ViveProofs.Packages.Reselection
