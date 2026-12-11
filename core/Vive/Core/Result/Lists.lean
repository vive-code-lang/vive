-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result

namespace Vive.Core.Result

theorem mapM_produced {xs : List α} {f : α → Result β} {ys : List β}
    (done : xs.mapM f = .ok ys) (hit : y ∈ ys) : ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases Except.ok.inj done; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at done
    obtain ⟨v,h,done⟩ := bind_ok done
    obtain ⟨vs,t,done⟩ := bind_ok done
    cases Except.ok.inj done
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨x,List.mem_cons_self,h⟩
    obtain ⟨a,ha,k⟩ := ih t hit
    exact ⟨a,List.mem_cons_of_mem _ ha,k⟩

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

theorem mapM_keeps {xs : List α} {f : α → Result β} {ys : List β}
    (done : xs.mapM f = .ok ys) (hit : x ∈ xs) : ∃ y ∈ ys, f x = .ok y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at done
    obtain ⟨b,made,done⟩ := bind_ok done
    obtain ⟨bs,rest,done⟩ := bind_ok done
    cases Except.ok.inj done
    rcases List.mem_cons.mp hit with rfl | mem
    · exact ⟨b,List.mem_cons_self,made⟩
    obtain ⟨y,here,ok⟩ := ih rest mem
    exact ⟨y,List.mem_cons_of_mem _ here,ok⟩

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
