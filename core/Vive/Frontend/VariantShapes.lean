-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Nominals
import Vive.Frontend.RecordForms

/-! Each source variant arm contributes a fresh tag and exactly the
    number of fields recorded under that tag. The declaration checker
    can then recover the nominal typing rules after layout ordering. -/

namespace Vive.Frontend

open Core Result

private abbrev Arms := MProd (Array (String × Nat)) (MProd (Array Field) (Std.HashSet String))

private structure Counted (s : Arms) : Prop where
  distinct : (s.1.toList.map Prod.fst).Nodup
  size : (s.1.toList.map Prod.snd).sum = s.2.1.size
  tagged : ∀ n ∈ s.1.toList.map Prod.fst, s.2.2.contains n

private theorem empty : Counted ⟨#[],#[],{}⟩ := ⟨by simp,rfl,by simp⟩

private theorem sum_one (xs : List Nat) (n : Nat) : (xs ++ [n]).sum = xs.sum + n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

private theorem Counted.append {fields : Array Field} (valid : Counted s)
    (fresh : ¬s.2.2.contains arm) (size : fields.size = s.2.1.size + n) :
    Counted ⟨s.1.push (arm,n),fields,s.2.2.insert arm⟩ := by
  have no : arm ∉ s.1.toList.map Prod.fst := fun h => fresh (valid.tagged _ h)
  constructor
  · simp only [Array.push_toList,List.map_append,List.map_cons,List.map_nil]
    refine List.pairwise_append.mpr ⟨valid.distinct,by simp,?_⟩
    intro a ha y hy e
    cases List.mem_singleton.mp hy
    exact no (e ▸ ha)
  · simp [sum_one,valid.size,size]
  intro name h
  simp only [Array.push_toList,List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton] at h
  rw [Std.HashSet.contains_insert]
  rcases h with old | rfl
  · exact Bool.or_eq_true_iff.mpr (.inr (valid.tagged _ old))
  simp

private theorem gather {xs : List α} {step : α → Arms → Result (ForInStep Arms)}
    (hit : forIn xs s step = .ok last) (start : Counted s)
    (next : ∀ x z t, Counted z → step x z = .ok t → ∃ after, t = .yield after ∧ Counted after) : Counted last := by
  induction xs generalizing s with
  | nil => cases Except.ok.inj hit; exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at hit
    obtain ⟨t,k,hit⟩ := bind_ok hit
    obtain ⟨v,rfl,good⟩ := next x s t start k
    exact ih hit good

private theorem payload {xs : List α} {f : α → Field} {start out : Array Field}
    (hit : (forIn xs start (fun x a => pure (.yield (a.push (f x)))) : Result _) = .ok out) :
    out.size = start.size + xs.length := by
  induction xs generalizing start with
  | nil => cases Except.ok.inj hit; simp
  | cons x xs ih =>
    rw [List.forIn_cons] at hit
    have len := ih (start := start.push (f x)) hit
    simp at len ⊢
    omega

theorem RecordSource.case_shape (ok : RecordSource.declaration resolve raw = .ok r) : Check.CaseShape r := by
  unfold RecordSource.declaration at ok
  by_cases flag : raw.isVariant
  case' neg =>
    simp only [if_neg flag] at ok
    repeat' first
      | obtain ⟨_,_,ok⟩ := bind_ok ok
      | solve | cases ok; exact .inl rfl
      | split at ok
      | dsimp only at ok
  simp only [flag,Bool.not_true,Bool.and_false,Bool.false_and,Bool.false_eq_true,if_true,if_false] at ok
  repeat' first
    | obtain ⟨_,work,ok⟩ := bind_ok ok
    | solve | contradiction
    | dsimp only at ok
    | split at ok
  cases Except.ok.inj ok
  have set := gather work empty (by
    intro words s t prior hit
    try simp only at hit
    split at hit <;> try contradiction
    obtain ⟨arm,_,hit⟩ := bind_ok hit
    split at hit <;> try contradiction
    rename_i fresh
    try simp only [pure_bind] at hit
    obtain ⟨fs,_,hit⟩ := bind_ok hit
    obtain ⟨_,_,hit⟩ := bind_ok hit
    split at hit <;> try contradiction
    try simp only [pure_bind] at hit
    obtain ⟨fields,more,hit⟩ := bind_ok hit
    cases Except.ok.inj hit
    exact ⟨_,rfl,prior.append fresh (payload more)⟩)
  exact .inr ⟨set.distinct,set.size⟩

theorem RecordSource.Issued.shape (hit : RecordSource.Issued r) : Check.CaseShape r := by
  obtain ⟨_,_,_,_,_,built⟩ := hit
  exact RecordSource.case_shape built

theorem declarations_shape (hit : declarations modules = .ok decls) :
    ∀ r ∈ decls.program.records, Check.CaseShape r :=
  fun r h => (declarations_issued hit r h).shape

theorem package_shape (hit : packageDeclarations modules imports = .ok (decls,headers)) :
    ∀ r ∈ decls.program.records, Check.CaseShape r :=
  fun r h => (package_issued hit r h).shape

end Vive.Frontend
