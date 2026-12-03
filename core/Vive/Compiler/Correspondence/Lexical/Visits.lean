-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Range

/-! A natural-number traversal of the original range. The history
    records the index at each body entry and the ordered requests.
    It distinguishes exhaustion of the range from an early exit. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Count

inductive Scan (name : String) (limit : UInt64) (body : Action) :
    Nat → Scope → List Nat → Bool → List Event → Flow → Prop where
  | done : Scan name limit body limit.toNat vars [] true [] (.inl (frame name limit limit.toNat vars))
  | stop (lt : i < limit.toNat) (ran : body (frame name limit i vars) trace x)
      (result : direction x = .inr out) : Scan name limit body i vars [i] false trace out
  | next (lt : i < limit.toNat) (ran : body (frame name limit i vars) left x)
      (again : direction x = .inl vars') (rest : Scan name limit body (i+1) vars' xs full right out) :
      Scan name limit body i vars (i::xs) full (left++right) out

/-- Each visit uses the next natural number, strictly below the saved
    endpoint. An exhausted traversal has precisely the full length. -/
theorem Scan.indices (s : Scan n u body i vars xs full trace out) :
    xs = List.range' i xs.length ∧ i+xs.length ≤ u.toNat ∧ (full = true → i+xs.length = u.toNat) := by
  induction s with
  | done => simp
  | stop h _ _ => simp [List.range']; omega
  | next lt _ _ _ ih =>
    simp only [List.length_cons,List.range'_succ,List.cons.injEq,true_and]
    exact ⟨ih.1, by omega,fun h => by have := ih.2.2 h; omega⟩

theorem Scan.complete (s : Scan n u body 0 vars xs true trace out) : xs = List.range u.toNat := by
  obtain ⟨order,_,len⟩ := s.indices
  simpa only [List.range_eq_range',show xs.length = u.toNat by simpa using len rfl] using order

private theorem Scan.repeats (s : Scan n u body i vars xs full trace out) (ok : Preserves body) :
    Region.Repeat (lap n body) (frame n u i vars) trace out := by
  induction s with
  | done => exact .stop (empty.mpr ⟨rfl,rfl⟩)
  | stop lt r eq => exact .stop ((visit ok lt).mpr ⟨_,r,by rw [eq]; rfl⟩)
  | next lt r eq _ ih => exact .more ((visit ok lt).mpr ⟨_,r,by rw [eq]; rfl⟩) ih

private theorem scan (ok : Preserves body) (r : Region.Repeat (lap n body) v trace out) :
    ∀ {u : UInt64} {i vars}, i ≤ u.toNat → v = frame n u i vars → ∃ xs full, Scan n u body i vars xs full trace out := by
  induction r with
  | stop last =>
    rintro u i vars bound rfl
    by_cases lt : i < u.toNat
    · obtain ⟨x,r,eq⟩ := (visit ok lt).mp last
      cases f : direction x <;> rw [f] at eq <;> cases eq
      exact ⟨_,_,.stop lt r f⟩
    have : i = u.toNat := by omega
    subst i
    obtain ⟨rfl,eq⟩ := empty.mp last
    cases eq; exact ⟨_,_,.done⟩
  | more first _ ih =>
    rintro u i vars bound rfl
    by_cases lt : i < u.toNat
    · obtain ⟨x,r,eq⟩ := (visit ok lt).mp first
      cases f : direction x <;> rw [f] at eq <;> cases eq
      obtain ⟨_,_,tail⟩ := ih lt rfl
      exact ⟨_,_,.next lt r f tail⟩
    have : i = u.toNat := by omega
    subst i
    obtain ⟨_,eq⟩ := empty.mp first
    cases eq

theorem repeat_iff (ok : Preserves body) (bound : i ≤ u.toNat) :
    Region.Repeat (lap n body) (frame n u i vars) trace out ↔ ∃ xs full, Scan n u body i vars xs full trace out :=
  ⟨fun r => scan ok r bound rfl,fun ⟨_,_,s⟩ => s.repeats ok⟩

def clean : Flow → Flow
  | .inl v => .inl (exitScope v)
  | .inr sig => .inr sig

private theorem follow : Region.cases (Region.seq (.pure exitScope) rest) (.pure Sum.inr) v trace out ↔
    Region.cases rest (.pure Sum.inr) (clean v) trace out := by
  cases v <;> simp [clean,Region.cases,Region.seq,Region.pure,and_assoc]

/-- The endpoint is evaluated once. Its value determines all subsequent
    tests even when the body writes the source of that endpoint. -/
theorem run_iff (ok : Preserves body) : run n bound body rest vars trace out ↔
    (∃ ws, (bound.eval vars).Early trace ws ∧ out = publishNow ws) ∨
    ((bound.eval vars).Run trace none ∧ out = .inr (.answer none)) ∨
      ∃ u before during after_ xs full y, (bound.eval vars).Run before (some u) ∧
        Scan n u body 0 vars xs full during y ∧ Region.cases rest (.pure Sum.inr) (clean y) after_ out ∧
        trace = before ++ during ++ after_ := by
  constructor
  · rintro ⟨_,_,_,r,s,rfl⟩
    rcases (Computation.run_handle _ _ _).mp r with ⟨x,e,rfl⟩|⟨ws,early,rfl⟩
    · right
      cases x with
      | none => obtain ⟨rfl,rfl⟩ := s; exact .inl ⟨by simpa using e,rfl⟩
      | some u =>
        obtain ⟨y,_,_,repeat_,finish_,rfl⟩ := s
        obtain ⟨xs,full,r⟩ := (repeat_iff (u := u) ok (Nat.zero_le _)).mp repeat_
        exact .inr ⟨u,_,_,_,xs,full,y,e,r,follow.mp finish_,(List.append_assoc ..).symm⟩
    · obtain ⟨rfl,rfl⟩ := s; exact .inl ⟨ws,by simpa using early,rfl⟩
  · rintro (⟨ws,early,rfl⟩|⟨e,rfl⟩|⟨u,a,b,c,xs,full,y,e,r,f,rfl⟩)
    · exact ⟨publishNow ws,trace,[],(Computation.run_handle _ _ _).mpr (.inr ⟨ws,early,rfl⟩),⟨rfl,rfl⟩,by simp⟩
    · exact ⟨.inr (.answer none),trace,[],(Computation.run_handle _ _ _).mpr (.inl ⟨none,e,rfl⟩),⟨rfl,rfl⟩,by simp⟩
    · exact ⟨.inl (frame n u 0 vars),a,b++c,(Computation.run_handle _ _ _).mpr (.inl ⟨_,e,rfl⟩),
             ⟨y,b,c,r.repeats ok,follow.mpr f,rfl⟩,List.append_assoc ..⟩

end Count

end Vive.Compiler.Correspondence.Lexical
