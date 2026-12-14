-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Model

/-! Insertion into a hole or at the end adds one payload to the
    resident sequence. Removing an occupied slot reverses
    that relation without moving any other payload. -/
namespace Vive.Core.Reference.Library.WordSet

open WordDeque (Image)
def Added (xs ys : List α) (k : α) :=
  ∃ a b, xs=a++b ∧ ys=a++k::b
namespace Added
variable {xs ys : List α} {k : α}
theorem size (h : Added xs ys k) : ys.length=xs.length+1 := by
  obtain ⟨a,b,rfl,rfl⟩ := h; simp [Nat.add_assoc]
theorem mem (h : Added xs ys k) (w) : w∈ys ↔ w=k ∨ w∈xs := by
  obtain ⟨a,b,rfl,rfl⟩ := h; simp only [List.mem_append,List.mem_cons]; exact or_left_comm
theorem unique (h : Added xs ys k) : ys.Nodup ↔ xs.Nodup ∧ k∉xs := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  have cat (a b : List α) : (a++b).Nodup ↔ a.Nodup ∧ b.Nodup ∧ ∀ p∈a, ∀ q∈b, p≠q := List.pairwise_append
  simp only [cat,List.nodup_cons,List.mem_append,not_or]
  constructor
  · rintro ⟨u,⟨notin,v⟩,diff⟩
    exact ⟨⟨u,v,fun p m q h => diff p m q (.tail _ h)⟩,fun m => diff k m k (.head _) rfl,notin⟩
  · rintro ⟨⟨u,v,diff⟩,out,no⟩
    refine ⟨u,⟨no,v⟩,fun p m q t => ?_⟩
    rcases List.mem_cons.mp t with rfl | t
    · exact fun e => out (e ▸ m)
    · exact diff p m q t
theorem append (xs : List α) (k) : Added xs (xs++[k]) k := ⟨xs,[],(List.append_nil _).symm,rfl⟩
end Added

namespace Cells
variable {K : Type} {s : Cells K} {i : Nat} {k : K}
def spare (s : Cells K) (i : Nat) := s[i]?=some none ∨ i=s.length
def put (s : Cells K) (i : Nat) (w : K) := if i=s.length then s++[some w] else s.set i (some w)
def erase (s : List (Option α)) (i : Nat) := s.set i none
@[simp] theorem some_ (w : K) (s) : values (some w::s)=w::values s := rfl
@[simp] theorem none_ (s : Cells K) : values (none::s)=values s := rfl
@[simp] theorem cat (s t : Cells K) : values (s++t)=values s++values t := List.filterMap_append
@[simp] theorem nil : values (K:=K) []=[] := rfl

private theorem edit {s : List α} (h : s[i]?=some x) (z) :
    ∃ a b, s=a++x::b ∧ s.set i z=a++z::b := by
  induction s generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero => cases h; exact ⟨[],ys,rfl,rfl⟩
    | succ i =>
      obtain ⟨a,b,e,g⟩ := ih h
      exact ⟨y::a,b,congrArg (List.cons y) e,congrArg (List.cons y) g⟩
theorem added (h : spare s i) (w) : Added (values s) (values (put s i w)) w := by
  rcases h with h | rfl
  · have lt := List.getElem?_eq_some_iff.mp h
    rw [put,if_neg (Nat.ne_of_lt lt.choose)]
    obtain ⟨a,b,e,g⟩ := edit h (some w)
    rw [g,e]; exact ⟨values a,values b,by simp,by simp⟩
  · simp only [put,↓reduceIte,cat,some_,nil]; exact Added.append ..
theorem removed {s : List (Option α)} {v : α} (h : s[i]?=some (some v)) :
    Added ((erase s i).filterMap id) (s.filterMap id) v := by
  obtain ⟨a,b,e,g⟩ := edit h none
  rw [erase,g,e]
  exact ⟨a.filterMap id,b.filterMap id,by simp,by simp⟩
theorem put_size (s : Cells K) (i w) : (put s i w).length = if i=s.length then s.length+1 else s.length := by
  unfold put; split <;> simp
@[simp] theorem erase_size (s : List (Option α)) (i) : (erase s i).length=s.length := List.length_set ..
theorem at_put (h : spare s i) (w) (j : Nat) : (put s i w)[j]? = if j=i then some (some w) else s[j]? := by
  rcases h with h | rfl
  · obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
    rw [put,if_neg (Nat.ne_of_lt lt)]
    by_cases eq : j=i
    · subst j; simp [lt]
    · simp [eq,Ne.symm eq]
  · rw [put,if_pos rfl]
    by_cases eq : j=s.length
    · subst j; simp [List.getElem?_append]
    rw [if_neg eq]
    by_cases lt : j<s.length
    · exact List.getElem?_append_left lt
    · rw [getElem?_neg (s++[some w]) j (by simp; omega),getElem?_neg s j lt]
theorem at_erase {s : List (Option α)} (h : i<s.length) (j : Nat) : (erase s i)[j]? = if j=i then some none else s[j]? := by
  by_cases eq : j=i
  · subst j; simp [erase,h]
  · simp [erase,eq,Ne.symm eq]
variable [Key K]

theorem place_put (h : spare s i) (c w) : placeAt c (put s i w) = place (placeAt c s) i (some (some (bucket c w))) := by
  funext j; simp only [placeAt,at_put h,place]; split <;> rfl
theorem place_erase (h : i<s.length) (c) : placeAt c (erase s i) = place (placeAt c s) i (some none) := by
  funext j; simp only [placeAt,at_erase h,place]; split <;> rfl
theorem image_put (h : spare s i) (w c) : image (put s i w) c=(image s c).put i w := by
  simp only [image,(added h w).size,Image.put,Image.write]
  congr 1; funext j; rw [at_put h]; by_cases e : j=i
  · simp [e]
  · simp [e,Ne.symm e]
theorem image_erase (h : s[i]?=some (some k)) (c) : image (erase s i) c=(image s c).take i := by
  have len : (values s).length=(values (erase s i)).length+1 := (removed h).size
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  simp only [image,len,Image.take,Image.write,Nat.add_sub_cancel]
  congr 1; funext j; rw [at_erase lt]; by_cases e : j=i
  · simp [e]
  · simp [e,Ne.symm e]
end Cells

end Vive.Core.Reference.Library.WordSet
