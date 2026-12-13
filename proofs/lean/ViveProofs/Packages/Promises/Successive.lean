-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises.Origin

/-! A succession of replacements can be checked against the first
    commitment, including a partial manifest supplied by a client. -/
namespace ViveProofs.Packages.Contracts
open Lean Vive.Core Vive.Compiler.Package

variable {u v : Public} {logical spec report next : Json} {modules : Modules} {keys : Keys}

theorem Domain.trans (first : Domain old mid) (second : Domain mid cur) : Domain old cur := by
  obtain ⟨a,b,pa,pb,ok⟩ := first
  obtain ⟨b',c,pc,pd,more⟩ := second
  cases Except.ok.inj (pb.symm.trans pc)
  exact ⟨a,c,pa,pd,Contracts.trans ok more⟩

theorem Preserves.trans (first : Preserves k old mid) (second : Preserves k mid cur) : Preserves k old cur := by
  unfold Preserves at *
  split <;> simp_all only []
  · exact second.trans first
  · exact first.trans second
  · exact first.trans second
  · exact first.trans second
  · exact first.trans second
  · exact second.trans first

theorem Entry.trans (a : Entry old mid) (b : Entry mid cur) (obj : Wire.Object.Valid mid) : Entry old cur := by
  refine ⟨a.1,fun k v requested => ?_⟩
  obtain ⟨w,found,ok⟩ := a.2 k v requested
  obtain ⟨x,chosen,more⟩ := b.2 k w ((Wire.Object.get obj).mp found)
  exact ⟨x,chosen,ok.trans more⟩

theorem Report.value (h : Report u logical keys modules report) (read : report.getObjVal? key = .ok obj) :
    Wire.Object.Valid obj := by
  rcases h.lookup.mp read with ⟨m,_,_,rfl⟩|⟨s,_,rfl⟩
  · exact Contracts.valid
  · rw [Contracts.scheme]; exact Wire.Object.valid _

theorem Contract.trans (h : Report u logical keys modules report)
    (a : Contract spec report) (b : Contract report next) : Contract spec next := by
  refine ⟨a.1,fun k v requested => ?_⟩
  obtain ⟨w,found,ok⟩ := a.2 k v requested
  obtain ⟨x,chosen,more⟩ := b.2 k w ((Wire.Object.get h.valid).mp found)
  exact ⟨x,chosen,ok.trans more (h.value found)⟩

theorem Report.names (h : Report u logical (some ks) modules report) : n ∈ Contracts.names report ↔ n ∈ ks := by
  simpa only [Contracts.names,List.map_reverse,List.mem_reverse] using h.exactly (n := n) rfl

theorem Report.reorder (h : Report u logical (some ks) modules report) (same : ∀ n, n ∈ ks ↔ n ∈ others) :
    Report u logical (some others) modules report := by
  have w : want (some ks) = want (some others) := by
    funext n
    apply Bool.eq_iff_iff.mpr
    simpa [want] using same n
  have visible : exposed (some ks) = exposed (some others) := by funext m; unfold exposed; rw [w]
  have a : sources (some ks) modules = sources (some others) modules := by unfold sources; rw [w]
  have b : declarations u (some ks) modules = declarations u (some others) modules := by
    unfold declarations physical
    rw [w,visible]
  have all : offeredFields u (some ks) modules = offeredFields u (some others) modules := by unfold offeredFields; rw [a,b]
  refine ⟨h.loaded,by rw [←a,←b]; exact h.fresh,?_,by rw [←all]; exact h.data⟩
  rw [←all]
  exact fun n hit => h.needed ((same n).mpr hit)

/-- If the intermediate release meets the client's promises, publishing
    its report for those entries supplies a contract whose replacements
    also meet the original client's promises. -/
theorem successive (first : Promises.check u logical spec = .ok ())
    (middle : Promises.describe u logical (some (names spec)) = .ok report)
    (second : Promises.check v next report = .ok ()) : Promises.check v next spec = .ok () := by
  obtain ⟨_,hit,passed⟩ := check.mp first
  cases Except.ok.inj (hit.symm.trans middle)
  obtain ⟨ms,h⟩ := describe.mp middle
  obtain ⟨last,issued,accept⟩ := check.mp second
  obtain ⟨ns,r⟩ := describe.mp issued
  exact check.mpr ⟨last,describe.mpr ⟨ns,r.reorder (fun n => h.names (n := n))⟩,Contract.trans h passed accept⟩

end ViveProofs.Packages.Contracts
