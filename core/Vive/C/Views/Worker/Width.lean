-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Blocks

/-! Values in a uint32_t object are represented by their
    zero-extended bits. Stores apply the C assignment conversion.
    The invariant holds across recursive calls because an addressed
    uint64_t parameter names an object of that exact type. -/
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

theorem Normalized.initial {params locals : Vars} (wide : ∀ v ∈ params, v.word32 = false) (args : s.size = params.length) :
    Normalized (params ++ locals) (s ++ Array.replicate locals.length none) := by
  intro i x seen low
  by_cases hi : i < params.length
  · have str := wide params[i] (List.getElem_mem hi)
    simp [word32,List.getElem?_append_left hi,hi,str] at low
  · have after_ : s.size ≤ i := by omega
    have bound := (Array.getElem?_eq_some_iff.mp seen).1
    simp only [Array.size_append,Array.size_replicate] at bound
    simp [Array.getElem?_append_right after_,show i-s.size<locals.length by omega] at seen

private theorem of_guard {b : Prop} [Decidable b] {u : Unit} (seen : guard b = some u) : b := by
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
    (routes.filterMap Call.Route.pointer).Nodup ∧ ∀ r ∈ routes, r.writes → word32 vars r.slot = false := by
  obtain ⟨_,_,more⟩ := Option.bind_eq_some.mp placed
  obtain ⟨_,_,guard_⟩ := Option.bind_eq_some.mp more
  obtain ⟨_,ok,last⟩ := Option.bind_eq_some.mp guard_
  cases last
  exact of_guard ok

theorem Normalized.restore (h : Normalized vars s) {site : Call.Site} (placed : site.routes vars params = some routes) :
    Normalized vars (Call.restore s t routes) := by
  intro i x seen low
  have missing : (routes.zipIdx.find? fun (r,_) => r.slot == i && r.writes) = none := by
    apply List.find?_eq_none.mpr
    rintro ⟨r,j⟩ mem hit
    obtain ⟨slot,writes⟩ := Bool.and_eq_true_iff.mp hit
    have member := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem)
    have width := (Call.Site.writes placed).2 _ member writes
    rw [beq_iff_eq.mp slot,low] at width
    contradiction
  have idx : i < s.size := by simpa [Call.restore] using (Array.getElem?_eq_some_iff.mp seen).1
  apply h _ low
  simpa [Call.restore,idx,missing] using seen

end Vive.C.Views
