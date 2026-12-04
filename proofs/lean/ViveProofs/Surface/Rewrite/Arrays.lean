-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Resolve.Rewrite

/-! A successful traversal of an ordered syntax array retains its
    length and transforms each original position independently. -/

namespace ViveProofs.Surface.Rewrite

open Vive.Surface

abbrev Each (r : α → β → Prop) (xs : Array α) (ys : Array β) :=
  ∀ i (a : i < xs.size) (b : i < ys.size), r xs[i] ys[i]

def Paired (r : α → β → Prop) (xs : Array α) (ys : Array β) := xs.size = ys.size ∧ Each r xs ys

theorem Paired.mem_left (h : Paired r xs ys) (mem : x ∈ xs) : ∃ y ∈ ys, r x y := by
  obtain ⟨i, l, rfl⟩ := Array.getElem_of_mem mem
  have b := h.1 ▸ l
  exact ⟨ys[i], Array.getElem_mem b, h.2 i l b⟩

theorem Paired.mem_right (h : Paired r xs ys) (mem : y ∈ ys) : ∃ x ∈ xs, r x y := by
  obtain ⟨i, b, rfl⟩ := Array.getElem_of_mem mem
  have l := h.1.symm ▸ b
  exact ⟨xs[i], Array.getElem_mem l, h.2 i l b⟩

theorem Paired.exists_iff {p : α → Prop} {q : β → Prop} (h : Paired (fun x y => p x ↔ q y) xs ys) :
    (∃ x ∈ xs, p x) ↔ (∃ y ∈ ys, q y) := by
  constructor
  · rintro ⟨x, mem, ok⟩
    obtain ⟨y, m, both⟩ := h.mem_left mem
    exact ⟨y, m, both.mp ok⟩
  · rintro ⟨y, mem, ok⟩
    obtain ⟨x, m, both⟩ := h.mem_right mem
    exact ⟨x, m, both.mpr ok⟩

theorem bind_ok {action : Except String α} {k : α → Except String β} :
    (action >>= k) = .ok out ↔ ∃ x, action = .ok x ∧ k x = .ok out := by
  cases action <;> simp [Bind.bind, Except.bind]

theorem pure_ok {x y : α} : (pure x : Except String α) = .ok y ↔ x = y :=
  ⟨Except.ok.inj, congrArg Except.ok⟩

def Ordered (r : α → β → Prop) (xs : List α) (ys : List β) :=
  xs.length = ys.length ∧ ∀ i (a : i < xs.length) (b : i < ys.length), r xs[i] ys[i]

theorem Ordered.cons : Ordered r (x :: xs) (y :: ys) ↔ r x y ∧ Ordered r xs ys := by
  constructor
  · rintro ⟨size, all⟩
    refine ⟨all 0 (by simp) (by simp), by simpa using size, ?_⟩
    exact fun i a b => all (i+1) (by simpa using a) (by simpa using b)
  · rintro ⟨one, size, all⟩
    refine ⟨by simp [size], ?_⟩
    intro i a b
    cases i with
    | zero => exact one
    | succ i => exact all i (by simpa using a) (by simpa using b)

theorem Paired.index {i : Nat} (h : Paired r xs ys) (source : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ r x y := by
  obtain ⟨a,rfl⟩ := Array.getElem?_eq_some_iff.mp source
  have b := h.1 ▸ a
  exact ⟨_,Array.getElem?_eq_getElem b,h.2 i a b⟩

theorem Paired.one (h : r x y) : Paired r #[x] #[y] := by
  refine ⟨rfl, ?_⟩
  intro i a b
  have : i = 0 := by simpa using a
  subst i
  exact h

theorem Paired.two (h : r x y) (k : r a b) : Paired r #[x, a] #[y, b] := by
  refine ⟨rfl, ?_⟩
  intro i l u
  have bound : i < 2 := l
  have : i = 0 ∨ i = 1 := by omega
  cases this with
  | inl zero => subst i; exact h
  | inr one => subst i; exact k

theorem Paired.single (h : Paired r xs #[y]) : ∃ x, xs = #[x] ∧ r x y := by
  obtain ⟨x,rfl⟩ := Array.size_eq_one_iff.mp (show xs.size = 1 from h.1)
  exact ⟨x,rfl,h.2 0 (by simp) (by simp)⟩

theorem Paired.lists (h : Paired r xs ys) : Ordered r xs.toList ys.toList := by
  simpa [Paired,Each,Ordered] using h

theorem Ordered.arrays (h : Ordered r xs ys) : Paired r xs.toArray ys.toArray := by
  simpa [Paired,Each,Ordered] using h

theorem Paired.adapt (h : Paired r xs ys) (k : ∀ x y, y ∈ ys → r x y → q x y) : Paired q xs ys :=
  ⟨h.1,fun i a b => k _ _ (Array.getElem_mem b) (h.2 i a b)⟩

theorem Paired.forall_iff {p : α → Prop} {q : β → Prop} (h : Paired (fun x y => p x ↔ q y) xs ys) :
    (∀ x ∈ xs, p x) ↔ (∀ y ∈ ys, q y) := by
  constructor
  · intro all y mem
    obtain ⟨x,hit,eq⟩ := h.mem_right mem
    exact eq.mp (all x hit)
  · intro all x mem
    obtain ⟨y,hit,eq⟩ := h.mem_left mem
    exact eq.mpr (all y hit)

theorem Paired.append (h : Paired r xs ys) (k : Paired r as bs) : Paired r (xs ++ as) (ys ++ bs) := by
  refine ⟨by simp [h.1,k.1],?_⟩
  intro i a b
  simp only [Array.getElem_append]
  by_cases old : i < xs.size
  · simp only [old,←h.1,dif_pos]
    exact h.2 _ _ _
  · simp only [old,←h.1,↓reduceDIte]
    exact k.2 _ _ _

theorem Paired.extract (h : Paired r xs ys) (a b) : Paired r (xs.extract a b) (ys.extract a b) := by
  refine ⟨by simp [h.1],?_⟩
  intro i x y
  simp only [Array.getElem_extract]
  exact h.2 _ _ _

theorem Paired.map_eq {r : α → β → Prop} {xs : Array α} {ys : Array β} {f : α → γ} {g : β → γ}
    (h : Paired r xs ys) (each : ∀ x y, r x y → f x = g y) : xs.map f = ys.map g := by
  apply Array.ext (by simp [h.1])
  intro i a b
  simp only [Array.getElem_map]
  exact each _ _ (h.2 i _ _)

theorem Paired.mapM_eq {m : Type → Type} [Monad m] [LawfulMonad m] {α β γ : Type}
    {r : α → β → Prop} {xs : Array α} {ys : Array β} {f : α → m γ} {g : β → m γ} (pair : Paired r xs ys)
    (same : ∀ x y, r x y → f x = g y) : xs.mapM f = ys.mapM g := by
  have lists (xs : List α) (ys : List β) (h : Ordered r xs ys) : xs.mapM f = ys.mapM g := by
    induction xs generalizing ys with
    | nil =>
      have : ys = [] := by simpa using h.1.symm
      cases this
      simp
    | cons x xs ih =>
      cases ys with
      | nil => cases h.1
      | cons y ys =>
        obtain ⟨xy,rest⟩ := Ordered.cons.mp h
        rw [List.mapM_cons,List.mapM_cons,ih _ rest,same _ _ xy]
  rw [Array.mapM_eq_mapM_toList,Array.mapM_eq_mapM_toList,lists _ _ pair.lists]

private theorem list_ok (f : α → Except String β) (xs : List α) (ys : List β) :
    xs.mapM f = .ok ys ↔ Ordered (fun x y => f x = .ok y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Ordered, pure_ok]
  | cons x xs ih =>
    rw [List.mapM_cons]
    simp only [bind_ok, pure_ok]
    cases ys with
    | nil => simp [bind_ok, pure_ok, Ordered]
    | cons y ys => simp [bind_ok, pure_ok, ih, Ordered.cons, and_assoc, exists_and_left]

theorem mapM_ok (f : α → Except String β) (xs : Array α) (ys : Array β) :
    xs.mapM f = .ok ys ↔ Paired (fun x y => f x = .ok y) xs ys := by
  have h := list_ok f xs.toList ys.toList
  rw [← Array.toList_mapM] at h
  have e : Ordered (fun x y => f x = .ok y) xs.toList ys.toList ↔ Paired (fun x y => f x = .ok y) xs ys := by
    simp [Ordered, Paired, Each]
  rw [← e, ← h]
  cases xs.mapM f <;> simp [Functor.map, Except.map, Array.toList_inj]

def Specifies (read : α → Except String β) (relation : α → β → Prop) (x : α) :=
  ∀ y, read x = .ok y ↔ relation x y

theorem mapM_spec {xs : Array α} {read : α → Except String β} (h : ∀ x ∈ xs, Specifies read relation x) :
    Specifies (Array.mapM read) (Paired relation) xs := by
  intro ys
  rw [mapM_ok]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun a => forall_congr' fun b =>
    h xs[i] (Array.getElem_mem a) ys[i]

def Possible (out : Except String α) := ∃ x, out = .ok x

theorem possible_pure (x : α) : Possible (pure x) := ⟨x, rfl⟩
theorem possible_bind {k : α → Except String β} (h : Possible a) (next : ∀ x, Possible (k x)) :
    Possible (a >>= k) := by
  obtain ⟨x, rfl⟩ := h
  exact next x

theorem possible_mapM {xs : Array α} {f : α → Except String β} (h : ∀ x ∈ xs, Possible (f x)) :
    Possible (xs.mapM f) := by
  let ys := Array.ofFn fun i : Fin xs.size => Classical.choose (h xs[i.val] (Array.getElem_mem i.isLt))
  refine ⟨ys, (mapM_ok ..).mpr ⟨by simp [ys], ?_⟩⟩
  intro i a b
  simpa [ys] using Classical.choose_spec (h xs[i] (Array.getElem_mem a))

end ViveProofs.Surface.Rewrite
