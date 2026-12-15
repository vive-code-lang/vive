-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts.Context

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

private def missing (c : Context) (s : Cache) :=
  (keys c).filter fun v => decide (s[v]? = none)

def rank (c : Context) (s : Cache) := (missing c s).length

theorem inserted (c : Context) (s : Cache) (v : Value) (k : Known) :
    rank c (s.insert v k) ≤ rank c s ∧
      (v ∈ keys c → s[v]? = none → rank c (s.insert v k) < rank c s) := by
  have sub : (missing c (s.insert v k)).Sublist (missing c s) := by
    apply List.sublist_filter_iff.mpr
    refine ⟨missing c (s.insert v k),List.filter_sublist,?_⟩
    symm
    apply List.filter_eq_self.mpr
    intro x hx
    have hit := of_decide_eq_true (List.mem_filter.mp hx).2
    rw [Std.HashMap.getElem?_insert] at hit
    split at hit <;> first | contradiction | exact decide_eq_true hit
  refine ⟨sub.length_le,fun member absent => Nat.lt_of_not_ge fun short => ?_⟩
  have prev : v ∈ missing c s := List.mem_filter.mpr ⟨member,decide_eq_true absent⟩
  rw [← sub.eq_of_length_le short] at prev
  have found := of_decide_eq_true (List.mem_filter.mp prev).2
  simp at found

end
end Memo

end Vive.Core.SSA.WordFacts
