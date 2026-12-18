-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProviderAuthorities
import ViveProofs.Packages.Dependencies

/-! A provider report propagates the keys of direct capabilities and
    workers with public operations. Cycles that reach no provider contribute
    no keys. The final theorem uses the compiler's worklist directly. -/
namespace ViveProofs.Packages.Operations

open Vive.Compiler.Package.Dependencies (names names_extend)
open Vive.Compiler.Package.Propagation (Table Work)
open Dependencies (strings Inherits)

variable (callers : Table (List String)) (role : String → Bool)

-- The executable shares the incoming list on the first update. Later
-- updates already have the caller's key when it has a public operation.
private def operations :=
  { names.flow callers with extend := fun n prior offer =>
      if prior.isEmpty && role n then some (n :: offer) else names.extend prior offer }

private def mark (n : String) (offer : List String) :=
  if role n ∧ offer ≠ [] then n :: offer else offer

private theorem marked : k ∈ mark role n offer ↔ k ∈ offer ∨ k = n ∧ role n ∧ offer ≠ [] := by
  unfold mark
  split <;> simp_all [or_comm]

private def flow :=
  { names.flow callers with extend := fun n x y => names.extend x (mark role n y) }

private def domain : Propagation.Domain (flow callers role) where
  le x y := x ⊆ y
  refl _ := fun {_} m => m
  trans h k := fun {_} m => k (h m)
  accept := mark role
  mono := by
    intro n x y sub k h
    rw [marked] at h ⊢
    rcases h with m | ⟨same,pub,ne⟩
    · exact .inl (sub m)
    · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ ne
      exact .inr ⟨same,pub, List.ne_nil_of_mem (sub hv)⟩
  unchanged h := strings.same h
  grows h := fun {_} m => (strings.union h _).mpr (.inl m)
  receives h := fun {_} m => (strings.union h _).mpr (.inr m)
  least h k g := fun {_} m => ((strings.union h _).mp m).elim (fun e => k e) (fun e => g e)

private theorem extend_eq (ne : offer ≠ []) (known : prior ≠ [] → role n → n ∈ prior) :
    (operations callers role).extend n prior offer = (flow callers role).extend n prior offer := by
  unfold operations flow
  dsimp only
  by_cases pub : role n
  · by_cases empty : prior = []
    · simp [empty,mark,ne,pub,names]
    · simp [List.isEmpty_iff,empty,mark,ne,pub,names_extend,known empty pub]
  · simp [pub,mark]

private structure Valid (w : Work (List String)) : Prop where
  queued : ∀ n ∈ w.pending, w.table.getD n [] ≠ []
  known : ∀ n, w.table.getD n [] ≠ [] → role n → n ∈ w.table.getD n []

private theorem update (ok : Valid role w) (ne : offer ≠ []) (n : String) :
    (operations callers role).update offer w n = (flow callers role).update offer w n ∧
      Valid role ((flow callers role).update offer w n) := by
  constructor
  · unfold Vive.Compiler.Package.Propagation.update
    rw [show (operations callers role).read w.table n = w.table.getD n [] from rfl,
        extend_eq callers role ne (ok.known n)]
    rfl
  · unfold Vive.Compiler.Package.Propagation.update
    split
    · exact ok
    · rename_i y change_
      change Valid role ⟨w.table.insert n y,n :: w.pending⟩
      have receives : mark role n offer ⊆ y := (domain callers role).receives change_
      constructor
      · intro t pending
        by_cases eq : n = t
        · subst t
          obtain ⟨k,mem⟩ := List.exists_mem_of_ne_nil _ ne
          simpa using List.ne_nil_of_mem (receives ((marked role).mpr (.inl mem)))
        · simpa [Std.HashMap.getD_insert,eq] using ok.queued t (by simpa [Ne.symm eq] using pending)
      · intro t
        by_cases eq : n = t
        · subst t
          intro _ pub
          simpa using receives ((marked role).mpr (.inr ⟨rfl,pub,ne⟩))
        · simpa [Std.HashMap.getD_insert,eq] using ok.known t

private theorem send (n : String) (xs : Table (List String)) (ns : List String)
    (ok : Valid role ⟨xs,n :: ns⟩) :
    (operations callers role).send n ⟨xs,ns⟩ = (flow callers role).send n ⟨xs,ns⟩ ∧
      Valid role ((flow callers role).send n ⟨xs,ns⟩) := by
  let offer := xs.getD n []
  have ne : offer ≠ [] := ok.queued n (by simp)
  have collect (ts : List String) (w : Work (List String)) (valid : Valid role w) :
      ts.foldl ((operations callers role).update offer) w = ts.foldl ((flow callers role).update offer) w ∧
        Valid role (ts.foldl ((flow callers role).update offer) w) := by
    induction ts generalizing w with
    | nil => exact ⟨rfl,valid⟩
    | cons t tail ih =>
      obtain ⟨same,good⟩ := update callers role valid ne t
      rw [List.foldl_cons,List.foldl_cons,same]
      exact ih _ good
  exact collect _ _ ⟨fun k mem => ok.queued k (List.mem_cons_of_mem _ mem),ok.known⟩

private def bound (keys : List String) (sites : ∀ n, callers.getD n [] ⊆ keys) :
    (domain callers role).Bound where
  limit := fun _ => keys
  closed := by
    intro n t edge k got
    rcases (marked role).mp got with m | ⟨rfl,_,_⟩
    · exact m
    · exact sites n edge
  names := keys
  targets n _ h := sites n h
  rank := fun _ v => (keys.map fun k => if k ∈ v then 0 else 1).sum
  decrease := by
    intro n x y z change_ valid
    obtain ⟨k,got,lack⟩ := strings.novel change_
    have grows : x ⊆ z := (domain callers role).grows change_
    change k ∈ z at got
    change k ∉ x at lack
    apply Propagation.Domain.sum_lower (valid got)
    · simp [got,lack]
    · intro i
      by_cases h : i ∈ x
      · simp [h,grows h]
      · simp only [h,↓reduceIte]; split <;> decide

private theorem solution (xs : Table (List String)) (pending keys : List String)
    (sites : ∀ n, callers.getD n [] ⊆ keys) (active : pending ⊆ keys)
    (start : ∀ n, xs.getD n [] = if n ∈ pending then [n] else []) :
    (domain callers role).Solution (xs.getD · []) (((operations callers role).solve xs pending).getD · []) := by
  apply Propagation.Domain.solveWith (bound callers role keys sites)
    (operations callers role) (Valid role) (send callers role)
  · constructor
    · intro n m
      simp [start,m]
    · intro n ne _
      by_cases m : n ∈ pending <;> simp [start,m] at *
  · intro n
    change xs.getD n [] ⊆ keys
    by_cases m : n ∈ pending
    · simpa [start,m] using active m
    · simp [start,m]
  · intro n off t _
    change mark role t (xs.getD n []) ⊆ xs.getD t []
    simp [mark,start,off]

/-- A path ends at a direct source or at a worker with a public
    operation that also has a path to a source. -/
def Needs (calls : String → String → Prop) (source : String → Prop) (key : String) :=
  Inherits calls fun n => key = n ∧ (source n ∨ role n ∧ Inherits calls source n)

private theorem reaches (h : Needs role calls source k n) : Inherits calls source n := by
  unfold Needs at h
  induction h with
  | own mem => exact mem.2.elim Inherits.own And.right
  | call via _ ih => exact .call via ih

private theorem solved (xs : Table (List String)) (pending keys : List String)
    (sites : ∀ n, callers.getD n [] ⊆ keys) (active : pending ⊆ keys)
    (start : ∀ n, xs.getD n [] = if n ∈ pending then [n] else []) :
    key ∈ ((operations callers role).solve xs pending).getD n [] ↔
      Needs role (fun x y => x ∈ callers.getD y []) (· ∈ pending) key n := by
  classical
  let calls := fun x y => x ∈ callers.getD y []
  let source := fun x => x ∈ pending
  let answer := (((operations callers role).solve xs pending).getD · [])
  have spec := solution callers role xs pending keys sites active start
  constructor
  · let ideal := fun n => keys.filter (fun k => Needs role calls source k n)
    have fact (k m) : k ∈ ideal m ↔ k ∈ keys ∧ Needs role calls source k m := by simp [ideal]
    have init : (domain callers role).Below (xs.getD · []) ideal := by
      intro m k h
      change k ∈ xs.getD m [] at h
      rw [start] at h
      split at h
      · rename_i hit
        cases List.mem_singleton.mp h
        exact (fact _ _).mpr ⟨active hit, .own ⟨rfl,.inl hit⟩⟩
      · cases h
    have closed : (domain callers role).Closed ideal := by
      intro c m via k h
      rcases (marked role).mp h with mem | ⟨eq,pub,ne⟩
      · obtain ⟨inside,path⟩ := (fact _ _).mp mem
        exact (fact _ _).mpr ⟨inside,.call via path⟩
      · subst k
        obtain ⟨a,mem⟩ := List.exists_mem_of_ne_nil _ ne
        have path := reaches role ((fact a c).mp mem).2
        exact (fact _ _).mpr ⟨sites c via,.own ⟨rfl,.inr ⟨pub,.call via path⟩⟩⟩
    intro m
    exact ((fact _ _).mp (spec.least ideal init closed n m)).2
  · have own (m) (h : m ∈ pending) : m ∈ answer m :=
      spec.grows m (by simp [start,h])
    have gained (m c) (via : calls m c) : mark role m (answer c) ⊆ answer m := spec.closed c m via
    have nonempty (m) (h : Inherits calls source m) : answer m ≠ [] ∧ (role m → m ∈ answer m) := by
      induction h with
      | own hit => exact ⟨List.ne_nil_of_mem (own _ hit), fun _ => own _ hit⟩
      | call via _ ih =>
        obtain ⟨a,mem⟩ := List.exists_mem_of_ne_nil _ ih.1
        exact ⟨List.ne_nil_of_mem (gained _ _ via ((marked role).mpr (.inl mem))),
          fun pub => gained _ _ via ((marked role).mpr (.inr ⟨rfl,pub,ih.1⟩))⟩
    intro h
    unfold Needs at h
    induction h with
    | own ok =>
      rcases ok with ⟨rfl,hit | ⟨pub,path⟩⟩
      · exact own _ hit
      · exact (nonempty _ path).2 pub
    | call via _ ih => exact gained _ _ via ((marked role).mpr (.inl ih))

/-- Exact for the graph and membership predicates supplied by the
    provider report. A node name can occur more than once. -/
theorem paths (nodes : List α) (name : α → String) (children : α → List String)
    (direct : String → Bool) (key n : String) :
    let index := nodes.foldl (init := {}) fun acc e =>
      names.add acc ⟨name e,children e,if direct (name e) then [name e] else []⟩
    key ∈ (Vive.Compiler.ProviderContract.paths index role).getD n [] ↔
      Needs role (fun x y => ∃ e ∈ nodes, name e = x ∧ y ∈ children e)
        (fun x => x ∈ nodes.map name ∧ direct x) key n := by
  let row := fun e => Vive.Compiler.Package.Dependencies.Row.mk
    (name e) (children e) (if direct (name e) then [name e] else [])
  let rs := nodes.map row
  let i := rs.foldl names.add {}
  have keyed : ∀ r ∈ rs, r.value = [] ∨ r.value = [r.name] := by
    intro r hit
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hit
    simp [row]
  obtain ⟨calls,seed⟩ := Dependencies.keyedIndex rs keyed
  have edges (x y) : x ∈ i.callers.getD y [] ↔ ∃ e ∈ nodes, name e = x ∧ y ∈ children e := by
    rw [calls]
    constructor
    · rintro ⟨r,mem,same,via⟩
      obtain ⟨e,hit,rfl⟩ := List.mem_map.mp mem
      exact ⟨e,hit,same,via⟩
    · rintro ⟨e,hit,same,via⟩
      exact ⟨row e,List.mem_map.mpr ⟨e,hit,rfl⟩,same,via⟩
  have sources (x) : x ∈ i.pending ↔ x ∈ nodes.map name ∧ direct x := by
    rw [(seed x).1]
    constructor
    · rintro ⟨r,hit,same,own⟩
      obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hit
      change name e = x at same
      exact ⟨List.mem_map.mpr ⟨e,mem,same⟩, by simpa [row,same] using own⟩
    · rintro ⟨hit,grant⟩
      obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hit
      exact ⟨row e,List.mem_map.mpr ⟨e,mem,rfl⟩,rfl,by simp [row,grant]⟩
  have sites (c) : i.callers.getD c [] ⊆ nodes.map name := by
    intro m h
    obtain ⟨e,mem,same,_⟩ := (edges m c).mp h
    exact List.mem_map.mpr ⟨e,mem,same⟩
  have result := solved i.callers role i.table i.pending (nodes.map name) sites
    (fun {_} h => ((sources _).mp h).1) (fun m => (seed m).2) (key := key) (n := n)
  simp only [edges,sources] at result
  simpa only [i,rs,List.foldl_map,row,operations,Vive.Compiler.ProviderContract.paths] using result

end ViveProofs.Packages.Operations
