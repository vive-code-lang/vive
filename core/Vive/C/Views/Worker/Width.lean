-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Route

/-! Values in a uint32_t object are represented by their
    zero-extended bits. Stores apply the C assignment conversion.
    The invariant holds across recursive calls because each addressed
    parameter names an object of that exact width. -/
namespace Vive.C.Views
variable {vars : Vars} {s t : Slots} {i : Nat} {x : UInt64}

def Fits (vars : Vars) (i : Nat) (x : UInt64) := word32 vars i → x.toNat < 2^32

def Normalized (vars : Vars) (s : Slots) := ∀ {i : Nat} {x}, s[i]? = some (some (.word x)) → Fits vars i x

theorem Fits.exact (h : Fits vars i x) : convert (word32 vars i) x = x := by
  unfold convert
  split
  · apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_toUInt32,Nat.mod_eq_of_lt (h (by assumption))]
  · rfl

theorem Normalized.read (h : Normalized vars s) (seen : readWord s i = some x) : Fits vars i x := by
  unfold readWord at seen
  split at seen <;> cases seen
  exact h (by assumption)

theorem Normalized.prefix_ {params locals : Vars} (h : Normalized (params ++ locals) s) : Normalized params s := by
  intro i x seen low
  have bound : i < params.length := by
    by_cases ok : i < params.length
    · exact ok
    · simp [word32,List.getElem?_eq_none (Nat.le_of_not_gt ok)] at low
  exact h seen (by simpa [word32,List.getElem?_append_left bound] using low)

theorem Normalized.wide (wide : Wide vars) : Normalized vars s := by
  intro i x _ low
  cases h : vars[i]? with
  | none => simp [word32,h] at low
  | some v => simp [word32,h,wide v (List.mem_of_getElem? h)] at low

theorem Normalized.inherited (h : Normalized vars s) : Normalized vars (inherit s) := by
  intro i x seen low
  simp only [inherit,Array.getElem?_map] at seen
  obtain ⟨a,t,eq⟩ := Option.map_eq_some'.mp seen
  obtain ⟨u,rfl,eq⟩ := Option.map_eq_some'.mp eq
  cases u <;> cases eq
  exact h t low

theorem Normalized.initial {params locals : Vars} (norm : Normalized params s) (args : s.size = params.length) :
    Normalized (params ++ locals) (s ++ Array.replicate locals.length none) := by
  intro i x seen low
  by_cases hi : i < params.length
  · have h : i < s.size := args.symm ▸ hi
    rw [Array.getElem?_append_left h] at seen
    exact norm seen (by simpa [word32,List.getElem?_append_left hi] using low)
  · have after_ : s.size ≤ i := by omega
    have bound := (Array.getElem?_eq_some_iff.mp seen).1
    simp only [Array.size_append,Array.size_replicate] at bound
    simp [Array.getElem?_append_right after_,show i-s.size<locals.length by omega] at seen

private theorem of_guard {b : Prop} {d : Decidable b} {u : Unit} (seen : @guard Option _ b d = some u) : b := by
  unfold guard at seen
  split at seen <;> first | assumption | contradiction

theorem Normalized.put (h : Normalized vars s) (put : putWord vars s p w = some t) : Normalized vars t := by
  obtain ⟨i,_,more⟩ := Option.bind_eq_some.mp put
  obtain ⟨_,ok,same⟩ := Option.bind_eq_some.mp more
  have hi : i < s.size := of_guard ok
  cases same
  intro j x seen low
  by_cases eq : j = i
  · subst j
    rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt hi,convert,if_pos low] at seen
    cases seen
    rw [UInt32.toNat_toUInt64]
    exact UInt32.toNat_lt _
  · rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (Ne.symm eq)] at seen
    exact h seen low

theorem Call.Site.writes {routes : List Call.Route} {site : Call.Site} (placed : site.routes vars params = some routes) :
    (routes.filterMap Call.Route.pointer).Nodup ∧ Call.matchesWidths vars params routes := by
  obtain ⟨_,_,more⟩ := Option.bind_eq_some.mp placed
  obtain ⟨_,_,guard_⟩ := Option.bind_eq_some.mp more
  obtain ⟨_,ok,last⟩ := Option.bind_eq_some.mp guard_
  cases last
  exact of_guard ok

private theorem placedWidth {site : Call.Site} (placed : site.routes vars params = some rs) (get : rs[j]? = some r) :
    (word32 params j → word32 vars r.slot) ∧ (r.writes → word32 vars r.slot = word32 params j) :=
  (Call.Site.writes placed).2 (r,j) (List.mem_zipIdx_iff_getElem?.mpr get)

private theorem sourceOf {vars : Vars} {m : Heap} {s : Slots} {r : Call.Route}
    (h : r.pass vars s m = some (some (.word x))) : s[r.slot]? = some (some (.word x)) := by
  unfold Call.Route.pass at h
  cases w : r.window with
  | none =>
    rw [w] at h
    have eq : Call.actual s r.slot = some (some (.word x)) := by
      cases wr : r.writes with
      | true => simpa [wr] using h
      | false =>
        simp only [wr,Bool.false_eq_true,if_false] at h
        cases val : Call.actual s r.slot with
        | none => simp [val] at h
        | some t => cases t <;> simp_all
    unfold Call.actual at eq
    split at eq
    · obtain ⟨_,_,bad⟩ := Option.map_eq_some'.mp eq
      cases bad
    · assumption
  | some win =>
    rw [w] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
    cases h

private theorem atRead {p : α → Option β} {rows : List α} (h : rows.mapM p = some vals) (get : vals[i]? = some v) :
    ∃ r, rows[i]? = some r ∧ p r = some v := by
  induction rows generalizing vals i with
  | nil => cases h; simp at get
  | cons r rs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨x,src,h⟩ := Option.bind_eq_some.mp h
    obtain ⟨xs,rest,h⟩ := Option.bind_eq_some.mp h
    cases h
    cases i with
    | zero => cases Option.some.inj get; exact ⟨_,rfl,src⟩
    | succ i => exact ih rest get

theorem Normalized.gather (h : Normalized vars s) {site : Call.Site} (placed : site.routes vars params = some rs)
    (read : Call.gather vars s m rs = some t) : Normalized params t := by
  intro j x seen low
  obtain ⟨xs,done,rfl⟩ := Option.map_eq_some'.mp read
  obtain ⟨r,mem,got⟩ := atRead done (i := j) (by simpa using seen)
  exact h (sourceOf got) ((placedWidth placed mem).1 low)

theorem Normalized.restore (h : Normalized vars s) {site : Call.Site} (placed : site.routes vars params = some routes)
    (result : Normalized params t) : Normalized vars (Call.restore s t routes) := by
  intro i x seen low
  have bound : i < s.size := by simpa [Call.restore] using (Array.getElem?_eq_some_iff.mp seen).1
  cases found : (routes.zipIdx.find? fun (r,_) => r.slot == i && r.writes) with
  | none =>
    apply h _ low
    simpa [Call.restore,bound,found] using seen
  | some pair =>
    obtain ⟨r,j⟩ := pair
    have pos := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some found)
    have use := List.find?_some found
    change (r.slot == i && r.writes) = true at use
    obtain ⟨idx,writes⟩ := Bool.and_eq_true_iff.mp use
    have match_ := (placedWidth placed pos).2 writes
    have width : word32 params j := by rw [←match_,beq_iff_eq.mp idx,low]
    have slot : t[j]! = some (.word x) := by simpa [Call.restore,bound,found] using seen
    apply result _ width
    by_cases has : j < t.size
    · rwa [getElem?_pos t j has,←getElem!_pos t j has,Option.some.injEq]
    · rw [getElem!_neg t j has] at slot
      cases slot

end Vive.C.Views
