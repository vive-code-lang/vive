-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeGrowth.Indexed

/-! Every constraint endpoint has an in-range index. A graph successor
    is precisely the target of an input constraint at that source. -/
namespace Vive.Core.TypeGrowth

def Within (ids : IDs) := ∀ v ∈ ids, ids[v]! < ids.size

private theorem interned : x ∈ intern ids v ↔ x = v ∨ x ∈ ids := by
  rw [intern,Std.HashMap.mem_insertIfNew,beq_iff_eq,eq_comm (a := v) (b := x)]

private theorem within (ok : Within ids) : Within (intern ids v) := by
  unfold intern
  intro key mem
  rw [Std.HashMap.getElem!_insertIfNew]
  split
  · rename_i fresh
    rw [Std.HashMap.size_insertIfNew,if_neg fresh.2]
    omega
  · rename_i prior
    exact Nat.lt_of_lt_of_le (ok key (Std.HashMap.mem_of_mem_insertIfNew' mem prior))
      Std.HashMap.size_le_size_insertIfNew

private structure Numbered (ids : IDs) : Prop where
  bound : Within ids
  distinct : ∀ x ∈ ids, ∀ y ∈ ids, ids[x]! = ids[y]! → x = y

private theorem Numbered.intern (h : Numbered ids) : Numbered (intern ids v) := by
  refine ⟨within h.bound,?_⟩
  unfold TypeGrowth.intern
  intro x hx y hy eq
  rw [Std.HashMap.getElem!_insertIfNew,Std.HashMap.getElem!_insertIfNew] at eq
  split at eq <;> split at eq
  · rename_i a b
    exact (beq_iff_eq.mp a.1).symm.trans (beq_iff_eq.mp b.1)
  · rename_i _ b
    exact ((Nat.ne_of_lt (h.bound y (Std.HashMap.mem_of_mem_insertIfNew' hy b))) eq.symm).elim
  · rename_i a _
    exact ((Nat.ne_of_lt (h.bound x (Std.HashMap.mem_of_mem_insertIfNew' hx a))) eq).elim
  · rename_i a b
    exact h.distinct _ (Std.HashMap.mem_of_mem_insertIfNew' hx a)
      _ (Std.HashMap.mem_of_mem_insertIfNew' hy b) eq

private theorem intern_size (ids) (v) : (intern ids v).size ≤ ids.size + 1 :=
  Std.HashMap.size_insertIfNew_le

private theorem numbered (es : List Edge) (ids : IDs) (ok : Numbered ids) :
    let all := es.foldl endpoints ids
    Numbered all ∧ all.size ≤ ids.size + 2 * es.length ∧
      (∀ key ∈ ids, key ∈ all) ∧ (∀ e ∈ es, e.src ∈ all ∧ e.dst ∈ all) := by
  induction es generalizing ids with
  | nil => exact ⟨ok,by simp,fun _ h => h,by simp⟩
  | cons e es ih =>
    let next := endpoints ids e
    have good : Numbered next := ok.intern.intern
    have cap : next.size ≤ ids.size + 2 := by
      have one := intern_size ids e.src
      have two := intern_size (intern ids e.src) e.dst
      unfold next endpoints
      omega
    obtain ⟨inside,size,keep,tail⟩ := ih next good
    refine ⟨inside,?_,fun v m => keep _ (interned.mpr (.inr (interned.mpr (.inr m)))),?_⟩
    · change (es.foldl endpoints next).size ≤ _
      simp only [List.length_cons]; omega
    intro x m
    rcases List.mem_cons.mp m with same | later
    · subst x; exact ⟨keep _ (by simp [next,endpoints,interned]),keep _ (by simp [next,endpoints,interned])⟩
    · exact tail _ later

private theorem numbering (es : List Edge) :
    Numbered (index es) ∧ (index es).size ≤ 2 * es.length ∧ ∀ e ∈ es, e.src ∈ index es ∧ e.dst ∈ index es := by
  obtain ⟨inside,bound,_,ends⟩ := numbered es (Std.HashMap.emptyWithCapacity es.length) (by constructor <;> simp [Within])
  exact ⟨inside,by simpa [index] using bound,ends⟩

theorem size (es : List Edge) : (index es).size ≤ 2*es.length := (numbering es).2.1

theorem present (h : e ∈ es) : e.src ∈ index es ∧ e.dst ∈ index es :=
  (numbering es).2.2 _ h

theorem index_bound (h : v ∈ index es) : (index es)[v]! < (index es).size :=
  (numbering es).1.bound _ h

theorem index_unique (a : x ∈ index es) (b : y ∈ index es) (same : (index es)[x]! = (index es)[y]!) : x = y :=
  (numbering es).1.distinct _ a _ b same

private theorem connect_size : (connect ids out e).size = out.size := by simp [connect]

private theorem gathered (ids : IDs) (es : List Edge) (initial : Network) :
    (es.foldl (connect ids) initial).size = initial.size := by
  induction es generalizing initial <;> simp_all [connect_size]

@[simp] theorem graph_size : (graph ids es).size = ids.size := by simp [graph,gathered]

def Arc (ids : IDs) (e : Edge) (x y : Nat) := y = ids[e.dst]! ∧ x = ids[e.src]!

private theorem outgoing (ids : IDs) (es : List Edge) (out : Network) (hi : x < out.size) :
    y ∈ (es.foldl (connect ids) out)[x]! ↔ y ∈ out[x]! ∨ ∃ e ∈ es, Arc ids e x y := by
  induction es generalizing out with
  | nil => simp
  | cons e es ih =>
    have add : y ∈ (connect ids out e)[x]! ↔ y ∈ out[x]! ∨ Arc ids e x y :=
      Vive.ControlFlow.Forest.inserted hi
    rw [List.foldl_cons,ih _ (by rw [connect_size]; exact hi),add]
    simp [or_assoc]

theorem arc_iff (hi : x < ids.size) : y ∈ (graph ids es)[x]! ↔ ∃ e ∈ es, Arc ids e x y := by
  let initial : Network := Array.replicate ids.size []
  have ok : x < initial.size := by simpa [initial]
  change y ∈ (es.foldl (connect ids) initial)[x]! ↔ _
  rw [outgoing _ _ _ ok,getElem!_pos initial x ok]
  simp [initial]

theorem valid (es : List Edge) : Vive.ControlFlow.Forest.Valid (graph (index es) es) := by
  intro x bound y next
  rw [graph_size] at bound ⊢
  obtain ⟨edge,m,rfl,_⟩ := (arc_iff bound).mp next
  exact index_bound (present m).2

theorem rows (es : List Edge) :
    Vive.ControlFlow.Components (graph (index es) es) (groups es) := by
  obtain ⟨gs,done⟩ := Option.isSome_iff_exists.mp (Vive.ControlFlow.components_iff.mpr (valid es))
  unfold groups
  rw [done]
  exact Vive.ControlFlow.components done

end Vive.Core.TypeGrowth
