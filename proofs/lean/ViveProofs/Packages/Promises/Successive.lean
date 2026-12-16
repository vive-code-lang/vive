-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises.Origin

/-! A succession of replacements can be checked against the first
    commitment, including a partial manifest supplied by a client. -/
namespace ViveProofs.Packages.Contracts
open Lean Vive.Core Vive.Compiler.Package

variable {u v : Public} {spec report next : Json} {keys : Keys}

private theorem WorkerField.trans (first : WorkerField k old mid) (second : WorkerField k mid cur) : WorkerField k old cur := by
  unfold WorkerField at *
  split <;> simp_all only []
  all_goals first | exact second.trans first | exact first.trans second

/-- A successful lookup returns a stored row, even in a nested promise. -/
private theorem findMem {t : Wire.ObjectTree.Tree Json} {label : String} {v : Json}
    (h : t.find compare label = some v) : (label,v) ∈ Wire.ObjectTree.rows t := by
  induction t with
  | leaf => contradiction
  | node _ a n w b ihA ihB =>
    simp only [RBNode.find] at h
    simp only [Wire.ObjectTree.rows,List.mem_append,List.mem_cons]
    cases eq : compare label n with
    | lt => exact .inl (ihA (by simpa [eq] using h))
    | gt => exact .inr (.inr (ihB (by simpa [eq] using h)))
    | eq =>
      have same := Std.LawfulEqCmp.eq_of_compare eq
      subst label
      simp_all

private theorem Matches.trans {p : String → Json → Json → Prop}
    (step : ∀ {k a b c}, p k a b → p k b c → p k a c)
    (first : Matches p old mid) (second : Matches p mid cur) : Matches p old cur := by
  refine ⟨first.1,fun k v requested => ?_⟩
  obtain ⟨w,found,ok⟩ := first.2 k v requested
  obtain ⟨t,rfl⟩ := second.1
  have hit : t.find compare k = some w := by
    unfold Json.getObjVal? at found
    cases h : t.find compare k <;> simp_all [pure,Except.pure,throw]
  obtain ⟨x,chosen,more⟩ := second.2 k w (findMem hit)
  exact ⟨x,chosen,step ok more⟩

theorem Preserves.trans (first : Preserves k old mid) (second : Preserves k mid cur) : Preserves k old cur := by
  unfold Preserves at *
  split <;> simp_all only []
  · exact Matches.trans (fun a b => Matches.trans WorkerField.trans a b) first second
  · exact WorkerField.trans first second

theorem Entry.trans (a : Entry old mid) (b : Entry mid cur) : Entry old cur :=
  Matches.trans Preserves.trans a b

theorem Report.value (h : Report u keys report) (read : report.getObjVal? key = .ok obj) :
    Wire.Object.Valid obj := by
  obtain ⟨_,_,_,rfl⟩ := h.lookup.mp read
  exact Contracts.valid

theorem Contract.trans (a : Contract spec report) (b : Contract report next) : Contract spec next :=
  Matches.trans (p := fun _ => Entry) (fun x y => Entry.trans x y) a b

theorem Report.names (h : Report u (some ks) report) : n ∈ Contracts.names report ↔ n ∈ ks := by
  simpa only [Contracts.names,List.map_reverse,List.mem_reverse] using h.exactly (n := n) rfl

theorem Report.reorder (h : Report u (some ks) report) (same : ∀ n, n ∈ ks ↔ n ∈ others) :
    Report u (some others) report := by
  have w : want (some ks) = want (some others) := by
    funext n
    apply Bool.eq_iff_iff.mpr
    simpa [want] using same n
  have visible : exposed (some ks) = exposed (some others) := by funext m; unfold exposed; rw [w]
  have all : offers (some ks) u = offers (some others) u := by unfold offers; rw [visible]
  refine ⟨by rw [←all]; exact h.unique,?_,by rw [←all]; exact h.data⟩
  rw [←all]
  exact fun n hit => h.needed ((same n).mpr hit)

/-- If the intermediate release meets the client's promises, publishing
    its report for those entries supplies a contract whose replacements
    also meet the original client's promises. -/
theorem successive (first : Promises.check u spec = .ok ())
    (middle : Promises.describe u (some (names spec)) = .ok report)
    (second : Promises.check v report = .ok ()) : Promises.check v spec = .ok () := by
  obtain ⟨_,hit,passed⟩ := check.mp first
  cases Except.ok.inj (hit.symm.trans middle)
  have h := describe.mp middle
  obtain ⟨last,issued,accept⟩ := check.mp second
  have r := describe.mp issued
  exact check.mpr ⟨last,describe.mpr (r.reorder (fun n => h.names (n := n))),Contract.trans passed accept⟩

end ViveProofs.Packages.Contracts
