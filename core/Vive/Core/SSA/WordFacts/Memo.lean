-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts.Definitions

/-! The finite keys used by recursive word queries. The key set and rank
    occur only in the termination proof. -/
namespace Vive.Core.SSA.WordFacts

namespace Memo
noncomputable section

def operands (op : Operation Binding Word) :=
  op.foldOperands [] (fun s _ _ => s) (fun s w => w :: s)

private def uses (s : Site) := match s.instruction with
  | .step op .. => (operands op).filterMap Word.value?
  | _ => []

def keys (c : Context) : List Value :=
  c.params.toList.flatMap (fun kv => kv.2.incoming.map Prod.snd) ++
    (default :: c.p.graph.sites.toList).flatMap uses

theorem input {c : Context} {p : Parameter} {v : Value} {edge src} (param : c.params[v]? = some p) (arrives : (edge,src) ∈ p.incoming) :
    src ∈ keys c :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨(v,p),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr param,
    List.mem_map.mpr ⟨(edge,src),arrives,rfl⟩⟩)

theorem arg {c : Context} {pc : Nat} (at_ : c.p.graph.sites[pc]!.instruction = .step op y n)
    (read : Word.use v ∈ operands op) : v ∈ keys c := by
  have site : c.p.graph.sites[pc]! ∈ default :: c.p.graph.sites.toList := by
    rw [getElem!_def]
    cases h : c.p.graph.sites[pc]? with
    | some s => exact .tail _ (Array.mem_toList.mpr (Array.mem_of_getElem? h))
    | none => exact .head _
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,site,?_⟩)
  rw [uses,at_]
  exact List.mem_filterMap.mpr ⟨.use v,read,rfl⟩

/-- A completed query retains all previously cached answers. -/
def Extends (a b : Cache) := ∀ (v : Value) f, a[v]? = some f → b[v]? = some f
abbrev Store (initial : Cache) := {s : Cache // Extends initial s}

theorem Extends.self : Extends s s := fun _ _ h => h
theorem Extends.trans (h : Extends a b) (g : Extends b c) : Extends a c := fun v f e => g v f (h v f e)

/-- The owner may replace its provisional entry after the recursive
queries finish. This key was fresh in the owner's starting cache. -/
theorem Extends.install (h : Extends a b) (fresh : a[v]? = none) : Extends a (b.insert v k) := by
  intro x f hit
  rw [Std.HashMap.getElem?_insert]
  split
  · rename_i eq
    cases eq_of_beq eq
    rw [fresh] at hit
    cases hit
  · exact h x f hit

theorem Extends.absent {v : Value} (h : Extends a b) (last : b[v]? = none) : a[v]? = none := by
  cases hit : a[v]? with
  | none => rfl
  | some f => rw [h v f hit] at last; cases last

private def missing (s : Cache) : List Value → Nat
  | [] => 0
  | v :: vs => if s[v]? = none then missing s vs + 1 else missing s vs

private theorem Extends.count (h : Extends a b) (vs : List Value) : missing b vs ≤ missing a vs := by
  induction vs with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    rw [missing,missing]
    by_cases g : b[v]? = none
    · simp [g,h.absent g,ih]
    · simp only [if_neg g]
      split <;> omega

private theorem Extends.fewer (h : Extends a b) (pending : a[v]? = none) (present : b[v]? ≠ none)
    (inList : v ∈ vs) : missing b vs < missing a vs := by
  induction inList with
  | head rest =>
    have := h.count rest
    simpa [missing,pending,present] using Nat.lt_succ_of_le this
  | tail w mem ih =>
    rw [missing,missing]
    by_cases g : b[w]? = none
    · simp [g,h.absent g,ih]
    · simp only [if_neg g]
      split <;> omega

def rank (c : Context) (v : Value) (s : Cache) :=
  missing s (keys c) + (if v ∈ keys c then 0 else 1)

theorem decreases {s : Cache} (next : src ∈ keys c) (pending : s[v]? = none)
    (grown : Extends (s.insert v {}) t) : rank c src t < rank c v s := by
  have lt : Extends s t := (Extends.self.install pending).trans grown
  simp only [rank,next,↓reduceIte,Nat.add_zero]
  split
  · rename_i member
    have present : t[v]? ≠ none := fun h => by simpa using grown.absent h
    exact lt.fewer pending present member
  · exact Nat.lt_succ_of_le (lt.count _)

end
end Memo

end Vive.Core.SSA.WordFacts
