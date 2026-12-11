-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Forwarding

/-! S-FRAME-001. Place forwarding is shared by physical calls, logical
    expression calls, record packing and field patterns. The forwarded
    operand occupies the same position as its formal in the call frame. -/
namespace Vive.Compiler.Correspondence.Framed

open Surface.Frame

def Explicit (spelling : α → String) (xs : List α) : Prop :=
  ∀ x ∈ xs, spelling x ≠ ".."

/-- With no range, the author supplies every operand. With one range,
    remove exactly as many formals from the two ends as the caller
    supplied explicitly there. Insert the remaining formals in order. -/
inductive Forward (spelling : α → String) : List α → List α → List α → Prop
  | explicit (plain : Explicit spelling args) : Forward spelling args fields args
  | range (marker : spelling mark = "..") (lhs : Explicit spelling before)
      (rhs : Explicit spelling after) (left : before.length = l.length)
      (right : after.length = r.length) :
      Forward spelling (before ++ mark :: after) (l ++ middle ++ r) (before ++ middle ++ after)

private def endOfPrefix (spelling : α → String) : List α → Prop
  | [] => True
  | x :: _ => spelling x = ".."

private theorem find_prefix (spelling : α → String) (args : List α) :
    ∃ before rest, args = before ++ rest ∧ Explicit spelling before ∧ endOfPrefix spelling rest := by
  induction args with
  | nil => exact ⟨[], [], rfl, by simp [Explicit], trivial⟩
  | cons x xs ih =>
    by_cases stop : spelling x = ".."
    · exact ⟨[], _, rfl, by simp [Explicit], stop⟩
    obtain ⟨before, rest, rfl, h, last⟩ := ih
    exact ⟨x :: before, rest, rfl, by simpa [Explicit] using And.intro stop h, last⟩

private theorem span_loop {spelling : α → String} (h : Explicit spelling before) (end_ : endOfPrefix spelling rest)
    (acc : List α) :
    List.span.loop (fun x => spelling x != "..") (before ++ rest) acc = (acc.reverse ++ before, rest) := by
  induction before generalizing acc with
  | nil =>
    cases rest <;> simp_all [endOfPrefix, List.span.loop]
  | cons x xs ih =>
    have ne := h x (by simp)
    simp only [List.cons_append, List.span.loop, bne_iff_ne.mpr ne]
    rw [ih (fun y mem => h y (by simp [mem]))]
    simp

private theorem span (h : Explicit spelling before) (end_ : endOfPrefix spelling rest) :
    List.span (fun x => spelling x != "..") (before ++ rest) = (before, rest) :=
  span_loop h end_ []

private theorem direct (site : Surface.Token) (h : Explicit spelling args) :
    forwardPlaces site args fields spelling s = .ok args s := by
  have split := span h (rest := []) trivial
  simp only [List.append_nil, bne] at split
  simp only [forwardPlaces, expandRange, expandRangeM, alignArguments, split]
  rfl

/-- A range delegates only the omitted positions to the operand reader.
    Success retains the explicit ends in order and the reader's final state. -/
theorem expandRangeM_iff (site : Surface.Token) (args : List α) (fields : List β)
    (test : α → Bool) (middle : α → List β → Compile (List α))
    (found : args.span (!test ·) = (before, mark :: after)) :
    expandRangeM site args fields test middle s = .ok actual t ↔
      after.any test = false ∧ before.length + after.length ≤ fields.length ∧
      ∃ items, middle mark ((fields.drop before.length).take
        (fields.length - before.length - after.length)) s = .ok items t ∧ actual = before ++ items ++ after := by
  simp only [expandRangeM,alignArguments,found,Nat.sub_sub]
  split
  · rename_i valid
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at valid
    simp only [valid.1,valid.2,true_and,pure_bind,bind,EStateM.bind,pure,EStateM.pure]
    cases middle mark ((fields.drop before.length).take (fields.length - (before.length + after.length))) s <;>
      simp [eq_comm,and_assoc,and_comm]
  · rename_i bad
    change (EStateM.Result.error _ _ = _) ↔ _
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at bad
    simp only [←and_assoc,bad,false_and,reduceCtorEq]

/-- The gap supplies operands for exactly the omitted fields. The same
    rule covers matching names, call modes and repeated constructor literals. -/
theorem expandRange_iff (site : Surface.Token) (args : List α) (fields : List β)
    (test : α → Bool) (operand : α → β → α)
    (found : args.span (!test ·) = (before, mark :: after)) :
    expandRange site args fields test operand s = .ok actual t ↔
      after.any test = false ∧ before.length + after.length ≤ fields.length ∧
      actual = before ++ ((fields.drop before.length).take
        (fields.length - before.length - after.length)).map (operand mark) ++ after ∧ t = s := by
  unfold expandRange
  rw [expandRangeM_iff site args fields test _ found]
  simp only [pure,EStateM.pure,EStateM.Result.ok.injEq,and_assoc,exists_eq_left']
  simp only [eq_comm,and_comm]

private theorem ranged (site : Surface.Token) (h : Explicit spelling before) (marker : spelling mark = "..") :
    forwardPlaces site (before ++ mark :: after) fields spelling s = .ok actual t ↔
      Explicit spelling after ∧ before.length + after.length ≤ fields.length ∧
      actual = before ++ (fields.drop before.length).take (fields.length - before.length - after.length) ++ after ∧ t = s := by
  have split := span h (rest := mark :: after) marker
  simp only [bne] at split
  simpa [forwardPlaces, Explicit, List.any_eq_false] using
    (expandRange_iff site (before ++ mark :: after) fields (fun x => spelling x == "..")
      (fun _ field => field) split (s := s) (actual := actual) (t := t))

/-- Exact success, including the case of an empty forwarded range. The
    operation itself leaves the lexical scope unchanged. -/
theorem forwardPlaces_iff :
    forwardPlaces site args fields spelling s = .ok actual t ↔ Forward spelling args fields actual ∧ t = s := by
  constructor
  · intro ran
    obtain ⟨before, rest, rfl, plain, mark⟩ := find_prefix spelling args
    cases rest with
    | nil =>
      simp only [List.append_nil, direct _ plain, EStateM.Result.ok.injEq] at ran ⊢
      obtain ⟨rfl, rfl⟩ := ran
      exact ⟨.explicit plain, rfl⟩
    | cons token after =>
      obtain ⟨rhs, size, rfl, rfl⟩ := (ranged _ plain mark).mp ran
      let l := fields.take before.length
      let tail := fields.drop before.length
      let len := fields.length - before.length - after.length
      let middle := tail.take len
      let r := tail.drop len
      have split : l ++ middle ++ r = fields := by
        rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
      have left : before.length = l.length := by simp [l]; omega
      have right : after.length = r.length := by simp [r, tail, len]; omega
      have result := Forward.range (middle := middle) mark plain rhs left right
      rw [split] at result
      exact ⟨result, rfl⟩
  · rintro ⟨valid, rfl⟩
    cases valid with
    | explicit plain => exact direct site plain
    | @range mark before after l middle r marker lhs rhs left right =>
      apply (ranged site lhs marker).mpr
      refine ⟨rhs, ?_, ?_, rfl⟩
      · simp only [List.length_append]; omega
      · rw [left, right]
        have size : l.length + (middle.length + r.length) - l.length - r.length = middle.length := by omega
        simp [List.append_assoc, size]

/-- An explicit prefix and suffix pin their slots. Between them the
    actual name is the formal at precisely the same index. -/
theorem forwarded_at (ran : forwardPlaces site (before ++ mark :: after) fields spelling s = .ok actual t)
    (marker : spelling mark = "..") (plain : Explicit spelling before) (i : Nat) :
    actual.length = fields.length ∧
      actual[i]? = if i < before.length then before[i]?
        else if i < fields.length - after.length then fields[i]?
        else after[i - (fields.length - after.length)]? := by
  obtain ⟨_, size, rfl, _⟩ := (ranged site plain marker).mp ran
  let middle := (fields.drop before.length).take (fields.length - before.length - after.length)
  have width : middle.length = fields.length - before.length - after.length := by
    simp [middle]; omega
  change (before ++ middle ++ after).length = _ ∧ (before ++ middle ++ after)[i]? = _
  constructor
  · simp only [List.length_append, width]; omega
  rw [List.append_assoc]
  split
  · exact List.getElem?_append_left (by omega)
  rw [List.getElem?_append_right (by omega)]
  split
  · rw [List.getElem?_append_left (by omega)]
    have bound : i-before.length < fields.length-before.length-after.length := by omega
    simp [middle, List.getElem?_take, List.getElem?_drop, bound, show before.length + (i-before.length) = i by omega]
  · rw [List.getElem?_append_right (by omega)]
    congr 1
    omega

/-- Select the formal slice by the forwarding relation. Operand expressions
    and target symbols are kept distinct during lexical lookup. -/
def forwarded (xs fields : List α) (spelling : α → String) : Core.Result (List α) := do
  let (actual, _) ← Surface.Pass.finish (Surface.Frame.forwardPlaces default xs fields spelling)
    {cursor := {path := "", tokens := #[]}, signature := default, file := none}
  return actual

end Vive.Compiler.Correspondence.Framed
