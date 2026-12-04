-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.KeyRequests.Emission
import ViveProofs.Cost.Postorder.Bounds
import Vive.Core.Check.Growth

/-! On admitted nominal declarations, even a rejected operand or dependency has a finite traversal. Success gives the exact worker inventory, its dependency order and the cost of computing it. -/
namespace ViveProofs.Cost.KeyRequests

open Vive.Core KeyLower KeyLower.Requests Result

open Vive.Analysis.Postorder
open Vive.Analysis.Reachable (Reach)
open Typing.Nominals (Shapes Admitted)
open Worklist (weight degree)

/-- The type inventory induced by the nominal rank covers every
    primitive, borrowed wrapper and instantiated field projection. -/
private theorem expand {s : Shapes rs seeds types} (known : x.2 ∈ types) (r : Recipe rs x ys) (h : y ∈ ys) :
    y.2 ∈ types := by
  cases r with
  | borrowed _ | fold => rw [List.mem_singleton.mp h]; exact known
  | scalar _ _ => cases h
  | record _ find =>
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp h
    exact s.fieldsAt known find (contained mem)

private def kinds : List Keys.Kind := [.hash,.equal,.compare,.hashRef,.equalRef,.compareRef,.foldRef]

private theorem every (k : Keys.Kind) : k ∈ kinds := by cases k <;> simp [kinds]

theorem inventory_finite (ok : Admitted rs) (initial : List Key) :
    ∃ keys : List Key, keys.Nodup ∧ ∀ k, k ∈ keys ↔ Reach initial (dependencies rs) k := by
  classical
  obtain ⟨rank,limit,r,b⟩ := ok.ranks
  obtain ⟨types,s⟩ := Typing.Nominals.finite_types r b (initial.map Prod.snd)
  have keep {k : Key} (m : Reach initial (dependencies rs) k) : k.2 ∈ types := by
    induction m with
    | root x => exact s.initial (List.mem_map_of_mem x)
    | step _ read hk ih => exact expand (s:=s) ih (recipe read) hk
  let all := kinds.flatMap fun k => types.map (k,·)
  have mem (k) (m : Reach initial (dependencies rs) k) : k ∈ all :=
    List.mem_flatMap.mpr ⟨_,every k.1,List.mem_map_of_mem (keep m)⟩
  let required := Std.HashSet.ofList (all.filter (fun k => decide (Reach initial (dependencies rs) k)))
  have nd : required.toList.Nodup := by simpa only [List.Nodup,beq_eq_false_iff_ne] using required.distinct_toList
  refine ⟨_,nd,fun k=>?_⟩
  simp [required,Std.HashSet.mem_iff_contains]
  exact mem k

/-- R counts direct operand occurrences and E counts dependency
    occurrences on distinct keys. Shared and repeated children contribute
    to E, but each key's recipe is expanded at most once. -/
def edges (p : Checked) := weight (degree (dependencies p.records))

structure Receipt (p : Checked) (all : List ProcInstance) (out : List Key) : Prop where
  source : (gather p all []).error? = none
  unique : out.Nodup
  exact_ : ∀ k, k ∈ out ↔ Demand p all k
  known : ∀ k ∈ out, Concrete p.records k.2
  order : ∀ k ∈ out, ∀ xs, Recipe p.records k xs → ∀ x ∈ xs, x ∈ out ∧ out.idxOf x < out.idxOf k
  cost : ∃ w, Postorder.Read (roots p all) (dependencies p.records) (.ok (out,false)) w ∧
    Postorder.Exact (roots p all) (dependencies p.records) out w ∧
    w.pops ≤ (all.map (width p)).sum + edges p out

theorem receipt (ok : requests p all = .ok out) : Receipt p all out := by
  obtain ⟨src,read⟩ := issued_iff.mp ok
  obtain ⟨nd,mem,closed⟩ := inventory read
  have exact_ (k) : k ∈ out ↔ Demand p all k := (mem k).trans (demands src)
  refine ⟨src,nd,exact_,?_,?_,?_⟩
  · intro k h
    apply represented ((exact_ k).mp h)
    intro key hit
    obtain ⟨xs,read_,_⟩ := closed _ ((exact_ key).mpr hit)
    exact ⟨xs,recipe read_⟩
  · intro k h xs r x hx
    exact ⟨closed.contains h ⟨_,r.lookup,hx⟩,(ordered_iff read).mpr rfl k h x ⟨_,r.lookup,hx⟩⟩
  obtain ⟨w,run,cost⟩ := Postorder.success read
  exact ⟨w,run,cost,by rw [cost.pops]; exact Nat.add_le_add_right (roots_length p all) _⟩

def Budget (p : Checked) (all : List ProcInstance) :=
  ∃ keys : List Key, keys.Nodup ∧ (∀ k, k ∈ keys ↔ Reach (roots p all) (dependencies p.records) k) ∧
    ∃ status w, Postorder.Read (roots p all) (dependencies p.records) status w ∧
      requests p all = result (gather p all []).error? status ∧
      Postorder.Budget (roots p all) (dependencies p.records) keys w ∧
      w.pops ≤ (all.map (width p)).sum + edges p keys

/-- Both successful and failing traversals inspect at most one recipe
    per key and visit at most the direct sites plus their edges. -/
theorem budget (ok : Admitted p.records) (all : List ProcInstance) : Budget p all := by
  obtain ⟨keys,nd,mem⟩ := inventory_finite ok (roots p all)
  have all_ : Postorder.Covered (roots p all) (dependencies p.records) keys :=
    ⟨fun k h => (mem k).mpr (.root h), fun _ h _ r k m => (mem k).mpr (.step ((mem _).mp h) r m)⟩
  obtain ⟨_,r,b⟩ := Postorder.bounded all_
  exact ⟨keys,nd,mem,_,_,r,resolve_eq ..,b,Nat.le_trans b.pops (Nat.add_le_add_right (roots_length p all) _)⟩

theorem admitted (ok : check input = .ok p) (all : List ProcInstance) : Budget p all := budget (check_nominals ok) all

def Supported (p : Checked) (all : List ProcInstance) :=
  (∀ e ∈ all.flatMap (events p), e.isOk) ∧
  (∀ k, Demand p all k → Concrete p.records k.2) ∧
  (∀ k, Demand p all k → ¬Path (dependencies p.records) k k)

private theorem source_iff (p : Checked) (all : List ProcInstance) :
    (∀ e ∈ all.flatMap (events p), e.isOk) ↔ (gather p all []).error? = none := by
  have s := gathered p all
  cases h : (gather p all []).error? <;> rw [h] at s
  · refine ⟨fun _ => rfl,fun _ ev m => ?_⟩
    rw [s] at m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl
  rename_i why
  obtain ⟨tail,eq_⟩ := s
  constructor
  · intro good
    have bad := good (.error why) (by rw [eq_];simp)
    cases bad
  intro bad; cases bad

theorem admits_iff (ok : Admitted p.records) : (∃ out, requests p all = .ok out) ↔ Supported p all := by
  constructor
  · rintro ⟨out,h⟩
    have receive := receipt h
    refine ⟨(source_iff ..).mpr receive.source,fun k m=> receive.known k ((receive.exact_ k).mpr m),?_⟩
    intro k m path
    have ck := (cycle_iff (issued_iff.mp h).2).mpr ⟨k,(demands receive.source).mpr m,path⟩
    cases ck
  rintro ⟨valid,known,acyclic⟩
  have ready := (source_iff ..).mp valid
  obtain ⟨keys,_,mem⟩ := inventory_finite ok (roots p all)
  have fs : Finite (roots p all) (dependencies p.records) := by
    refine ⟨keys,fun _ h => (mem _).mpr (.root h),?_⟩
    intro k m
    have use_ := (mem k).mp m
    obtain ⟨ys,r⟩ := (known k ((demands ready).mp use_)).recipe
    exact ⟨ys,r.lookup,fun _ h => (mem _).mpr (.step use_ r.lookup h)⟩
  obtain ⟨xs,flag,run⟩ := admits.mpr fs
  cases flag
  · exact ⟨xs,issued_iff.mpr ⟨ready,run⟩⟩
  obtain ⟨k,h,back⟩ := (cycle_iff run).mp rfl
  exact (acyclic k ((demands ready).mp h) back).elim

end ViveProofs.Cost.KeyRequests
