-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Scope

/-! Each successful comparison in a lexical count loop admits
    the current natural index. The next index fits the word carrier.
    Body assignments may change visible values while the saved cursor
    and limit retain their values. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Count

def frame (name : String) (limit : UInt64) (i : Nat) (vars : Scope) : Scope :=
  (.named name,[i.toUInt64])::(.cursor,[i.toUInt64])::(.limit,[limit])::vars

private theorem kept (h : Scope.Update [] (frame name limit i vars) out) :
    ∃ w xs, out = (.named name,w)::(.cursor,[i.toUInt64])::(.limit,[limit])::xs := by
  cases h with
  | cons _ rest =>
    cases rest with
    | cons a rest =>
      cases rest with
      | cons b last =>
        simp [Scope.visible] at a b
        cases a; cases b
        exact ⟨_,_,rfl⟩

@[simp] private theorem cursor_named : (Binding.cursor == .named name) = false := rfl
@[simp] private theorem limit_named : (Binding.limit == .named name) = false := rfl
@[simp] private theorem limit_cursor : (Binding.limit == .cursor) = false := rfl

private theorem test {limit : UInt64} (small : i ≤ limit.toNat) :
    choice condition (frame name limit i vars) = .done
      (if i < limit.toNat then .inl (.inl (frame name limit i vars)) else .inl (.inr (frame name limit i vars))) := by
  have v : (UInt64.ofNat i).toNat = i := by have := limit.toNat_lt; simp [UInt64.toNat_ofNat']; omega
  by_cases h : i < limit.toNat <;>
    simp [choice,condition,Scalar.eval,Scalar.value,Computation.asWord,Packet.one,frame,List.lookup,Computation.handle,Computation.bind,Computation.thenSome,comparison,boolWord,
      Core.IR.WordRelation.holds,decideBranch,v,h]

private theorem step {limit : UInt64} (h : Scope.Update [] (frame name limit i vars) out) (inside : i < limit.toNat) :
    advance name out = .done (.inl (frame name limit (i+1) (exitScope out))) := by
  obtain ⟨w,xs,rfl⟩ := kept h
  have v : (UInt64.ofNat i).toNat = i := by have := limit.toNat_lt; simp [UInt64.toNat_ofNat']; omega
  have next : i+1 < 2^64 := Nat.lt_of_le_of_lt inside limit.toNat_lt
  have plus : Word.applyWord "+" false (UInt64.ofNat i) 1 = some (i+1).toUInt64 := by
    simp [Word.applyWord,Word.arithmetic,Arithmetic.fits,Arithmetic.exactValue,v,next]
  simp [advance,increment,Scalar.eval,Scalar.value,Computation.asWord,Packet.one,List.lookup,Computation.handle,Computation.bind,Computation.thenSome,operation,plus,move,
    Scope.assign,frame,exitScope]

def direction : Flow → Scope ⊕ Flow
  | .inl vars | .inr (.again vars) => .inl (exitScope vars)
  | .inr (.leave vars) => .inr (.inl vars)
  | .inr (.answer v) => .inr (.inr (.answer v))

private def advancedFlow (name : String) (limit : UInt64) (i : Nat) : Flow → Flow
  | .inl vars | .inr (.again vars) => .inl (frame name limit (i+1) (exitScope vars))
  | v => v

private theorem restored (update : Changed (frame n u i vars) r) (h : i < u.toNat) :
    Region.cases (Computation.action (advance n)) (.pure Sum.inr) (finish r) log out ↔
      log = [] ∧ out = advancedFlow n u i r := by
  rcases r with xs|(xs|xs|v)
  · simp [Region.cases,finish,Computation.action,step update h,advancedFlow]
  · rfl
  · simp [Region.cases,finish,Computation.action,step update h,advancedFlow]
  · rfl

private theorem then_pure : Region.seq r (.pure f) x log result ↔ ∃ t, r x log t ∧ result = f t := by
  simp [Region.seq,Region.pure,and_assoc]

private theorem pass_iff (ok : Preserves body) (hit : i < u.toNat) :
    pass n body (frame n u i vars) log result ↔
      ∃ x, body (frame n u i vars) log x ∧ result = advancedFlow n u i x := by
  constructor
  · rintro ⟨_,_,_,a,b,rfl⟩
    obtain ⟨x,r,rfl⟩ := then_pure.mp a
    obtain ⟨rfl,rfl⟩ := (restored (ok r) hit).mp b
    simp only [List.append_nil]
    exact ⟨x,r,rfl⟩
  · rintro ⟨x,r,rfl⟩
    exact ⟨finish x,log,[],then_pure.mpr ⟨x,r,rfl⟩,
      (restored (ok r) hit).mpr ⟨rfl,rfl⟩,by simp⟩

private theorem select_iff (small : i ≤ u.toNat) :
    select condition y no (frame n u i vars) log out ↔
    (if i < u.toNat then y else no) (frame n u i vars) log out := by
  by_cases h : i < u.toNat <;> simp [select,Region.seq,Region.cases,Computation.action,test small,h,and_assoc]

abbrev lap (n : String) (body : Action) := iteration condition (pass n body)

theorem empty : lap n body (frame n u u.toNat vars) log out ↔
    log = [] ∧ out = .inr (.inl (frame n u u.toNat vars)) := by
  unfold lap iteration
  simp [then_pure,select_iff (Nat.le_refl _),Region.pure,Flow.recur,and_assoc]

theorem visit (ok : Preserves body) (hit : i < u.toNat) :
    lap n body (frame n u i vars) log out ↔ ∃ x, body (frame n u i vars) log x ∧
      out = Sum.map (frame n u (i+1)) id (direction x) := by
  have eq (x : Flow) : (advancedFlow n u i x).recur = Sum.map (frame n u (i+1)) id (direction x) := by
    rcases x with v|(l|r|a) <;> rfl
  unfold lap iteration
  simp only [then_pure,select_iff (Nat.le_of_lt hit),if_pos hit,pass_iff ok hit]
  constructor
  · rintro ⟨_,⟨x,r,rfl⟩,rfl⟩; exact ⟨x,r,eq x⟩
  · rintro ⟨x,r,rfl⟩; exact ⟨_,⟨x,r,rfl⟩,(eq x).symm⟩

end Count

end Vive.Compiler.Correspondence.Lexical
