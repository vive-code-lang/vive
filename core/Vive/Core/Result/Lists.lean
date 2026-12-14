-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result
import Vive.Analysis.Indexed.Monadic

namespace Vive.Core.Result

/-- Success means the individual results occur in the same order. -/
theorem mapM_ok_iff {xs : List α} {f : α → Result β} {ys : List β} :
    xs.mapM f = .ok ys ↔ xs.map f = ys.map Except.ok := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [pure,Except.pure]
  | cons x xs ih =>
    cases ys <;> simp only [List.mapM_cons,List.map_cons,List.map_nil,List.cons.injEq,←ih]
    all_goals cases f x <;> cases xs.mapM f <;> simp [bind,Except.bind,pure,Except.pure]

theorem mapM_length {xs : List α} {f : α → Result β} (run : xs.mapM f = .ok ys) :
    ys.length = xs.length := by
  simpa using congrArg List.length (mapM_ok_iff.mp run).symm

theorem mapM_source {xs : List α} {f : α → Result β} {i : Nat}
    (run : xs.mapM f = .ok ys) (hit : ys[i]? = some y) : ∃ x, xs[i]? = some x ∧ f x = .ok y := by
  have eq := congrArg (fun us => us[i]?) (mapM_ok_iff.mp run)
  cases found : xs[i]? <;> simp [found,hit] at eq
  exact ⟨_,rfl,eq⟩

theorem mapM_target {xs : List α} {f : α → Result β} {i : Nat}
    (run : xs.mapM f = .ok ys) (hit : xs[i]? = some x) : ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  have eq := congrArg (fun us => us[i]?) (mapM_ok_iff.mp run)
  cases found : ys[i]? <;> simp [found,hit] at eq
  exact ⟨_,rfl,eq⟩

theorem mapM_mem_iff {xs : List α} {f : α → Result β} (run : xs.mapM f = .ok ys) :
    y ∈ ys ↔ ∃ x ∈ xs, f x = .ok y := by
  simpa using congrArg (fun us => Except.ok y ∈ us) (mapM_ok_iff.mp run).symm

theorem mapM_produced {xs : List α} {f : α → Result β} {ys : List β}
    (done : xs.mapM f = .ok ys) (hit : y ∈ ys) : ∃ x ∈ xs, f x = .ok y :=
  (mapM_mem_iff done).mp hit

theorem mapM_keeps {xs : List α} {f : α → Result β} {ys : List β}
    (done : xs.mapM f = .ok ys) (hit : x ∈ xs) : ∃ y ∈ ys, f x = .ok y := by
  obtain ⟨_,key⟩ := List.getElem?_of_mem hit
  obtain ⟨y,dst,read⟩ := mapM_target done key
  exact ⟨y,List.mem_of_getElem? dst,read⟩

/-- Flattening succeeds with the given postcondition precisely when each
    call succeeds and its entire result satisfies the postcondition. -/
theorem flatMapM_ok_iff {xs : List α} {f : α → Result (List β)} {p : β → Prop} :
    (∃ out, xs.flatMapM f = .ok out ∧ ∀ y ∈ out, p y) ↔
      ∀ x ∈ xs, ∃ ys, f x = .ok ys ∧ ∀ y ∈ ys, p y := by
  induction xs with
  | nil => simp [pure, Except.pure]
  | cons x xs ih =>
    rw [List.forall_mem_cons, ←ih, List.flatMapM_cons]
    cases f x <;> cases xs.flatMapM f <;>
      simp [bind, Except.bind, pure, Except.pure, -List.mem_append, List.forall_mem_append]

theorem flatMapM_keeps {xs : List α} {f : α → Result (List β)}
    (done : xs.flatMapM f = .ok out) (hit : x ∈ xs) : ∃ ys, f x = .ok ys ∧ ys ⊆ out :=
  flatMapM_ok_iff.mp ⟨out, done, fun _ h => h⟩ x hit

theorem flatMapM_produced {xs : List α} {f : α → Result (List β)}
    (done : xs.flatMapM f = .ok out) (hit : y ∈ out) : ∃ x ∈ xs, ∃ ys, f x = .ok ys ∧ y ∈ ys := by
  let origin := fun z => ∃ x ∈ xs, ∃ ys, f x = .ok ys ∧ z ∈ ys
  obtain ⟨_, ok, all⟩ := (flatMapM_ok_iff (p := origin)).mpr fun x used => by
    obtain ⟨ys, one, _⟩ := flatMapM_keeps done used
    exact ⟨ys, one, fun _ h => ⟨x, used, ys, one, h⟩⟩
  cases Except.ok.inj (done.symm.trans ok)
  exact all _ hit

theorem mapM_list {xs : Array α} {f : α → Result β} {ys : Array β} (ok : xs.mapM f = .ok ys) :
    xs.toList.mapM f = .ok ys.toList := by
  rw [←Array.toList_mapM,ok]
  rfl

theorem mapM_size {xs : Array α} {f : α → Result β} {ys : Array β} (ok : xs.mapM f = .ok ys) :
    ys.size = xs.size := mapM_length (mapM_list ok)

theorem mapM_array_source {xs : Array α} {f : α → Result β} {i : Nat}
    (run : xs.mapM f = .ok ys) (hit : ys[i]? = some y) : ∃ x, xs[i]? = some x ∧ f x = .ok y := by
  simpa using mapM_source (mapM_list run) (i := i) (by simpa using hit)

theorem mapIdxM_size {xs : Array α} {f : Nat → α → Result β} (ok : xs.mapIdxM f = .ok ys) :
    ys.size = xs.size := by
  rw [Analysis.Indexed.mapIdxM_array] at ok
  simpa using mapM_size ok

theorem mapIdxM_source {xs : Array α} {f : Nat → α → Result β} {i : Nat}
    (ok : xs.mapIdxM f = .ok ys) (hit : ys[i]? = some y) : ∃ x, xs[i]? = some x ∧ f i x = .ok y := by
  rw [Analysis.Indexed.mapIdxM_array] at ok
  obtain ⟨⟨x,j⟩,at_,value⟩ := mapM_array_source ok hit
  rw [Array.getElem?_zipIdx] at at_
  obtain ⟨_,origin,eq⟩ := Option.map_eq_some.mp at_
  cases eq
  exact ⟨_,origin,by simpa using value⟩

theorem foldlM_inv {xs : List α} {step : σ → α → Result σ}
    (done : xs.foldlM step initial = .ok result) (P : σ → Prop) (start : P initial)
    (moved : ∀ x ∈ xs, ∀ a b, P a → step a x = .ok b → P b) : P result := by
  induction xs generalizing initial with
  | nil => cases done; exact start
  | cons x xs ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨_,first,last⟩ := bind_ok done
    exact ih last (moved x List.mem_cons_self _ _ start first) (fun y h => moved y (List.mem_cons_of_mem _ h))

theorem foldlM_array_inv {xs : Array α} {step : σ → α → Result σ}
    (done : xs.foldlM step initial = .ok result) (P : σ → Prop) (start : P initial)
    (moved : ∀ x ∈ xs, ∀ a b, P a → step a x = .ok b → P b) : P result := by
  rw [←Array.foldlM_toList] at done
  exact foldlM_inv done P start fun x mem => moved x (Array.mem_toList_iff.mp mem)

theorem forIn'_inv {xs : List α} {step : (a : α) → a ∈ xs → σ → Result (ForInStep σ)}
    (done : forIn' xs initial step = .ok result) (P : σ → Prop) (start : P initial)
    (moved : ∀ x mem a b, P a → step x mem a = .ok b → match b with | .done c | .yield c => P c) :
    P result := by
  induction xs generalizing initial with
  | nil => cases done; exact start
  | cons x xs ih =>
    rw [List.forIn'_cons] at done
    obtain ⟨next, first, last⟩ := bind_ok done
    have valid := moved _ List.mem_cons_self _ _ start first
    cases next
    · cases last; exact valid
    · exact ih last valid (fun a h => moved a (List.mem_cons_of_mem _ h))

theorem forIn_inv {xs : List α} {step : α → σ → Result (ForInStep σ)}
    (done : forIn xs initial step = .ok result) (P : σ → Prop) (start : P initial)
    (moved : ∀ x ∈ xs, ∀ a b, P a → step x a = .ok b → match b with | .done c | .yield c => P c) :
    P result :=
  forIn'_inv done P start moved

theorem each {step : α → β → Result (ForInStep β)} {xs : List α} {p : α → Prop}
    (done : forIn xs initial step = .ok out)
    (checked : ∀ x prev ack, step x prev = .ok ack → (∃ next, ack = .yield next) ∧ p x) :
    ∀ x ∈ xs, p x := by
  induction xs generalizing initial with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at done
    obtain ⟨ack,h,done⟩ := bind_ok done
    obtain ⟨⟨_,rfl⟩,req⟩ := checked x _ _ h
    exact List.forall_mem_cons.mpr ⟨req,ih done⟩

/-- A sequence of checks succeeds exactly when every input passes. -/
theorem forM_ok_iff {xs : List α} {f : α → Result Unit} :
    xs.forM f = .ok () ↔ ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp [pure,Except.pure]
  | cons x xs ih =>
    change (f x >>= fun _ => xs.forM f) = .ok () ↔ _
    rw [List.forall_mem_cons,←ih]
    cases f x <;> simp [bind,Except.bind]

theorem forM_ok {xs : List α} {f : α → Result Unit} (ok : xs.forM f = .ok ())
    (member : x ∈ xs) : f x = .ok () :=
  forM_ok_iff.mp ok _ member

theorem forIn_keeps {xs : List α} {step : α → σ → Result (ForInStep σ)}
    (done : forIn xs initial step = .ok result) (P : σ → Prop) (from_ : P initial ∨ d ∈ xs)
    (moved : ∀ x a b, step x a = .ok b → ∃ c, b = .yield c ∧ ((P a ∨ d = x) → P c)) :
    P result := by
  induction xs generalizing initial with
  | nil => cases done; simpa using from_
  | cons x xs ih =>
    rw [List.forIn_cons] at done
    obtain ⟨next,first,last⟩ := bind_ok done
    obtain ⟨value,rfl,keep⟩ := moved _ _ _ first
    refine ih last ?_
    rcases from_ with prev | mem
    · exact .inl (keep (.inl prev))
    rcases List.mem_cons.mp mem with eq | mem
    · exact .inl (keep (.inr eq))
    · exact .inr mem

theorem of_mapError {v : Result α} (h : v.mapError f = .ok x) : v = .ok x := by
  cases v <;> simp [Except.mapError] at *; assumption

end Vive.Core.Result
