-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Check.Duties
import Vive.Core.Result
import Std.Data.HashMap.Lemmas

/-! Surface transfers operate on the logical duty stack after argument evaluation.
    These theorems concern the checker's decisions at that point. -/
namespace Vive.Surface.Ownership.Check

private theorem lookup_older (xs : List Duty) (m : SiteMap Duty) (key : Nat × Nat) :
    (xs.foldl (fun names d =>
      match d.identity with
      | .inl k => names.insertIfNew k d
      | .inr _ => names) m)[key]? =
    m[key]?.or (xs.find? (·.identity == .inl key)) := by
  induction xs generalizing m with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, ih, List.find?_cons]
    cases d.identity with
    | inr _ => rfl
    | inl k =>
      have test : ((.inl k : DutyId) == .inl key) = (k == key) := rfl
      rw [test]
      rw [Std.HashMap.getElem?_insertIfNew]
      by_cases same : k = key
      · subst k
        simp only [Std.HashMap.mem_iff_contains, Std.HashMap.contains_eq_isSome_getElem?]
        cases m[key]? <;> simp
      · simp [beq_eq_false_iff_ne.mpr same]

/-- The first occurrence of the original binder wins. A temporary has no
    binding site, even if it shares its producer's source coordinates. -/
theorem Live.named?_eq (types : TypeEnv) (stack : List Duty) (key : Nat × Nat) :
    (Live.ofStack types stack).named? key = stack.find? (·.identity == .inl key) := by
  cases stack with
  | nil => rfl
  | cons d ds =>
    cases top : (d.identity == .inl key) with
    | true => simp [Live.ofStack, Live.named?, List.find?_cons, top]
    | false =>
      simpa [Live.ofStack, Live.named?, List.find?_cons, top, Thunk.get] using lookup_older ds {} key

theorem Live.pending_eq (types : TypeEnv) (stack : List Duty) :
    (Live.ofStack types stack).pending.get = stack.any (fun d => !d.retained && types.isPending d.ty) := by
  cases stack <;> rfl

variable (c : Walk) (move : DutyId → Option Site) (target : Option (Token × String × String))

private theorem walk_prefix (stack kept : List Duty) (held : Option Duty) (count : Nat)
    (p q : FunctionPlan) (out : List Duty)
    (ok : (consume.walk c move target kept held stack count).run p = .ok (out, q)) :
    ∃ front rest, stack = front ++ rest ∧ out = kept.reverse ++ front.filter Duty.retained ++ rest ∧
      (held.isSome → front = []) ∧
      front.countP (!·.retained) = min count (stack.countP fun d => (move d.identity).isSome) ∧
      ∀ d ∈ front, (move d.identity).isSome = !d.retained ∧
        (d.retained = false → c.residents.any (fun loan => d.identity == .inl loan.parent) = false) := by
  induction stack generalizing count kept held with
  | nil =>
    cases count <;> simp [consume.walk, StateT.run_pure] at ok
    all_goals cases ok; exact ⟨[], [], by simp⟩
  | cons d stack ih =>
    cases count with
    | zero =>
      simp [consume.walk, StateT.run_pure] at ok
      cases ok; exact ⟨[], d :: stack, by simp⟩
    | succ n =>
      rw [consume.walk.eq_3] at ok
      cases m : move d.identity with
      | some site =>
        simp only [m] at ok
        cases parent : c.residents.any (fun loan => d.identity == .inl loan.parent) with
        | true => simp only [parent, ↓reduceIte] at ok; cases ok
        | false =>
          simp only [parent, Bool.false_eq_true, ↓reduceIte, pure_bind] at ok
          cases mode : d.retained with
          | true => simp only [mode, ↓reduceIte] at ok; cases ok
          | false =>
            simp only [mode, Bool.false_eq_true, ↓reduceIte, pure_bind] at ok
            cases held with
            | some top => cases ok
            | none =>
              obtain ⟨front, rest, parts, result, _, size, eligible⟩ := ih kept none n ok
              refine ⟨d :: front, rest, by simp [parts], by simp [mode, result], by simp, ?_, ?_⟩
              · simp [List.countP_cons, mode, m, size, Nat.succ_min_succ]
              · rw [List.forall_mem_cons]
                exact ⟨⟨by simp [m, mode], fun _ => parent⟩, eligible⟩
      | none =>
        simp only [m] at ok
        let next := if d.retained then held else held <|> some d
        obtain ⟨front, rest, parts, result, stop, size, eligible⟩ := ih (d :: kept) next (n+1) ok
        by_cases blocked : next.isSome
        · have := stop blocked
          subst front
          exact ⟨[], d :: stack, by simpa [m, List.countP_cons, ←parts] using And.intro result size⟩
        · have borrowed : d.retained = true := by
            cases role : d.retained
            · cases held <;> simp [next, role] at blocked
            · rfl
          refine ⟨d :: front, rest, by simp [parts], by simp [borrowed,result], ?_, ?_, ?_⟩
          · simp [next, borrowed] at blocked
            simp [blocked]
          · simp [List.countP_cons, borrowed, m, size]
          · rw [List.forall_mem_cons]
            exact ⟨by simp [borrowed,m], eligible⟩

private theorem stack_ofStack (types : TypeEnv) (stack : List Duty) :
    (Live.ofStack types stack).stack = stack := by cases stack <;> rfl

/-- On a successful transfer the checker removes a prefix of the owed owners.
    Borrowed inputs keep their order, and no removed owner is a live resident's parent. -/
theorem consume_prefix (live after : Live) (count : Nat) (p q : FunctionPlan)
    (ok : (consume c live count move target).run p = .ok (after,q)) :
    ∃ front rest, live.stack = front ++ rest ∧ after.stack = front.filter Duty.retained ++ rest ∧
      front.countP (!·.retained) = min count (live.stack.countP fun d => (move d.identity).isSome) ∧
      ∀ d ∈ front, (move d.identity).isSome = !d.retained ∧
        (d.retained = false → c.residents.any (fun loan => d.identity == .inl loan.parent) = false) := by
  by_cases zero : count = 0
  · simp [consume, zero, StateT.run_pure] at ok
    cases ok
    exact ⟨[],live.stack,by simp [zero]⟩
  · simp only [consume, beq_iff_eq, zero, ↓reduceIte, StateT.run_bind, StateT.run_pure, pure_bind] at ok
    obtain ⟨⟨stack,plan⟩,step,done⟩ := Core.Result.bind_ok ok
    cases done
    simpa [stack_ofStack] using walk_prefix c move target live.stack [] none count p plan stack step

/-- If the count covers every selected duty, exactly the unselected stack survives. -/
theorem consume_all {live after : Live} {count p q}
    (ok : (consume c live count move target).run p = .ok (after,q))
    (bound : (live.stack.countP fun d => (move d.identity).isSome) ≤ count) :
    after.stack = live.stack.filter (fun d => !(move d.identity).isSome) := by
  obtain ⟨front,rest,parts,result,size,chosen⟩ := consume_prefix c move target live after count p q ok
  have marked : (front.countP fun d => (move d.identity).isSome) = front.countP (!·.retained) :=
    List.countP_congr fun d h => by rw [(chosen d h).1]
  have unused : (rest.countP fun d => (move d.identity).isSome) = 0 := by
    rw [Nat.min_eq_right bound, parts, List.countP_append, marked] at size
    omega
  rw [result, parts, List.filter_append]
  congr 1
  · exact List.filter_congr fun d h => by simp [(chosen d h).1]
  · symm
    exact List.filter_eq_self.mpr fun d h => by simp [List.countP_eq_zero.mp unused d h]

/-- Borrowed inputs keep their positions relative to every surviving duty.
    Only an unpinned prefix of the other duties may leave the stack. -/
def TakesPrefix (residents : List ResidentSite) (before after : List Duty) : Prop :=
  ∃ front rest, before = front ++ rest ∧ after = front.filter Duty.retained ++ rest ∧
    ∀ d ∈ front, d.retained = false → residents.any (fun loan => d.identity == .inl loan.parent) = false

private theorem consume_order {c : Walk} {live after : Live} {count move target p q}
    (ok : (consume c live count move target).run p = .ok (after,q)) :
    TakesPrefix c.residents live.stack after.stack := by
  obtain ⟨front,rest,parts,result,_,chosen⟩ := consume_prefix c move target live after count p q ok
  exact ⟨front,rest,parts,result,fun d h => (chosen d h).2⟩

theorem transfer_order {live after : Live} {ls operands p q}
    (ok : (transfer c ls live operands target).run p = .ok (after,q)) :
    TakesPrefix c.residents live.stack after.stack := by
  simp only [transfer, StateT.run_bind] at ok
  obtain ⟨⟨⟨count,inputs⟩,plan⟩,_,done⟩ := Core.Result.bind_ok ok
  exact consume_order done

theorem takeNamed_order {live after : Live} {ls e p q}
    (ok : (takeNamed c ls live e).run p = .ok (after,q)) :
    TakesPrefix c.residents live.stack after.stack := by
  unfold takeNamed at ok
  split at ok
  · rw [StateT.run_bind] at ok
    obtain ⟨_,_,done⟩ := Core.Result.bind_ok ok
    exact consume_order done
  · cases ok

private theorem eq_named {id : DutyId} {key : Nat × Nat}
    (same : id == .inl key) : id = .inl key := by
  cases id with
  | inl k =>
    change (k == key) = true at same
    rw [eq_of_beq same]
  | inr _ => contradiction

private theorem one_owed (xs : List Duty) (n : xs.countP (!·.retained) = 1) :
    ∃ left d right, xs = left ++ d :: right ∧ xs.filter Duty.retained = left ++ right ∧
      left.all Duty.retained ∧ d.retained = false := by
  induction xs with
  | nil => contradiction
  | cons d xs ih =>
    cases kept : d.retained
    · simp [List.countP_cons,kept] at n
      have all : xs.filter Duty.retained = xs :=
        List.filter_eq_self.mpr n
      exact ⟨[],d,xs,by simp [kept,all]⟩
    · simp [List.countP_cons,kept] at n
      obtain ⟨left,v,right,eq,rest,all,mode⟩ := ih n
      exact ⟨d :: left,v,right,by simp [eq],by simp [kept,rest],by simp [kept,all],mode⟩

/-- A successful move from a named binding removes exactly its
    innermost owed duty. All earlier duties are borrowed. -/
theorem takeNamed_exact {ls e p q} {stack : List Duty} {after : Live}
    (ok : (takeNamed c ls (Live.ofStack c.types stack) e).run p = .ok (after,q)) :
    ∃ t v left d right, e = .name t ∧ localAt? c ls t = some v ∧
      d.identity = .inl v.token.toSite.key ∧ left.all Duty.retained ∧ d.retained = false ∧
      stack = left ++ d :: right ∧ after.stack = left ++ right := by
  unfold takeNamed at ok
  split at ok
  · rename_i t
    rw [StateT.run_bind] at ok
    obtain ⟨⟨d,plan⟩,found,done⟩ := Core.Result.bind_ok ok
    change (do
      let some duty := (localAt? c ls t).bind (fun v => (Live.ofStack c.types stack).named? v.token.toSite.key)
        | problem c t.toSite _
      return duty : CheckM Duty).run p = .ok (d,plan) at found
    cases selected : localAt? c ls t with
    | none => simp [selected] at found; cases found
    | some v =>
      rw [selected,Option.some_bind,Live.named?_eq] at found
      split at found
      · rename_i duty lookup
        cases found
        have same := List.find?_some lookup
        let take := fun id : DutyId => if id == d.identity then some t.toSite else none
        obtain ⟨front,rest,start,finish,size,chosen⟩ :=
          consume_prefix c take none _ _ 1 _ _ done
        rw [stack_ofStack] at start size
        have count : 0 < stack.countP (fun x => (take x.identity).isSome) := by
          apply List.countP_pos_iff.mpr
          refine ⟨d,List.mem_of_find?_eq_some lookup,?_⟩
          have hit : (d.identity == d.identity) = true := by simpa only [eq_named same] using same
          simp [take,hit]
        rw [Nat.min_eq_left count] at size
        obtain ⟨left,moved,right,split,kept,borrows,owned⟩ := one_owed front size
        have key := (chosen moved (by simp [split])).1
        simp [take,owned,eq_named same] at key
        exact ⟨t,v,left,moved,right ++ rest,rfl,selected,eq_named key,borrows,owned,
          by simp [start,split],by simp [finish,kept]⟩
      · cases found
  · cases ok

private theorem retained_of_same {xs ys : List Duty}
    (same : sameState xs ys) (borrowed : ys.all Duty.retained) : xs.all Duty.retained := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      change ((x == y) && sameState xs ys) = true at same
      change (y.retained && ys.all Duty.retained) = true at borrowed
      change (x.retained && xs.all Duty.retained) = true
      simp only [Bool.and_eq_true_iff] at same borrowed ⊢
      refine ⟨?_, ih same.2 borrowed.2⟩
      have agrees := (Bool.and_eq_true_iff.mp same.1).2
      change (x.custody == y.custody) = true at agrees
      unfold Duty.retained at borrowed ⊢
      cases a : x.custody <;> cases b : y.custody <;> simp [a,b] at * <;> contradiction

/-- An accepted exit restores the borrowed stack. Only failure can leave
    owed duties. The plan records every one in stack order. -/
theorem exit_order {s live failure message p q}
    (borrowed : c.expected.all Duty.retained)
    (ok : (checkExit c s live failure message).run p = .ok ((),q)) :
    let owed := live.stack.filter (not ∘ Duty.retained)
    sameState (live.stack.filter Duty.retained) c.expected ∧
      (owed ≠ [] → failure = true ∧ (∀ d ∈ owed, d.policy.isSome) ∧
        q.failures[s.key]? = some ⟨owed.toArray⟩) := by
  dsimp only
  unfold checkExit at ok
  rw [List.partition_eq_filter_filter] at ok
  dsimp only at ok
  split at ok
  · rename_i same
    have all := List.all_eq_true.mp (retained_of_same same borrowed)
    rw [List.filter_eq_self.mpr all]
    have empty : (live.stack.filter (not ∘ Duty.retained)) = [] :=
      List.filter_eq_nil_iff.mpr (fun x h => by simp [all x h])
    simp [empty,same]
  · split at ok
    · rename_i passing
      simp only [Bool.not_eq_true, Bool.and_eq_true_iff, List.all_eq_true] at passing
      cases ok
      refine ⟨passing.1.2, fun _ => ⟨passing.1.1,passing.2,?_⟩⟩
      simp [Std.HashMap.getElem?_insert]
    · cases ok

/-- On refusal after a successful transfer, the original owed stack
    splits into the transferred prefix and the marked cleanup suffix. -/
theorem transfer_failure {s ls operands p q r} {before after : Live}
    (borrowed : c.expected.all Duty.retained)
    (move : (transfer c ls before operands target).run p = .ok (after,q))
    (leave : (propagateExit c s after).run q = .ok ((),r)) :
    let owed := after.stack.filter (not ∘ Duty.retained)
    ∃ taken, before.stack.filter (not ∘ Duty.retained) = taken ++ owed ∧
      sameState (before.stack.filter Duty.retained) c.expected ∧
      (owed ≠ [] → (∀ d ∈ owed, d.policy.isSome) ∧
        r.failures[s.key]? = some ⟨owed.toArray⟩) := by
  obtain ⟨front,rest,start,finish,_⟩ := transfer_order c target move
  obtain ⟨kept,recorded⟩ := exit_order c borrowed leave
  refine ⟨front.filter (not ∘ Duty.retained), ?_, ?_, fun remaining => (recorded remaining).2⟩
  · simp [start,finish,List.filter_append,List.filter_filter]
  · simpa [start,finish,List.filter_append,List.filter_filter] using kept

end Vive.Surface.Ownership.Check
