-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! Reachability with a failing transfer. A successful traversal is the least closed set. -/
namespace Vive.Analysis.Reachable

/-- A successful worklist traversal, including discovery order. -/
inductive Scan {α : Type} [BEq α] (callees : α → Except String (List α)) :
    List α → List α → List α → Prop where
  | finish : Scan callees [] seen seen.reverse
  | skip (known : seen.contains current = true) (rest : Scan callees pending seen found) :
      Scan callees (current :: pending) seen found
  | visit (fresh : seen.contains current = false) (called : callees current = .ok children)
      (rest : Scan callees (children ++ pending) (current :: seen) found) :
      Scan callees (current :: pending) seen found

variable {α : Type} [BEq α]

private abbrev Scanned (callees : α → Except String (List α))
    (pending seen : List α) :=
  { out : Except String (List α) // ∀ found, out = .ok found → Scan callees pending seen found }

private instance {callees : α → Except String (List α)} {pending seen : List α} : Inhabited (Scanned callees pending seen) :=
  ⟨⟨.error "",fun _ bad => by cases bad⟩⟩

variable [Hashable α] [LawfulBEq α]

private structure Index (seen : List α) where
  members : Std.HashSet α
  exact : ∀ x, members.contains x = seen.contains x

private def Index.empty : Index ([] : List α) := ⟨{},by simp⟩

private def Index.add (idx : Index seen) (x : α) : Index (x :: seen) :=
  ⟨idx.members.insert x,fun y => by
    by_cases same : x = y <;> simp [Std.HashSet.contains_insert,List.contains_cons,idx.exact,same,Ne.symm]⟩

private def walk (callees : α → Except String (List α))
    (pending seen : List α) (idx : Index seen) : Option (Scanned callees pending seen) := do
  match pending with
  | [] => return ⟨.ok seen.reverse, fun _ hit => by cases hit; exact .finish⟩
  | current :: pending =>
    if known : idx.members.contains current then
      let tail ← walk callees pending seen idx
      return ⟨tail.val, fun found hit => .skip ((idx.exact current) ▸ known) (tail.property found hit)⟩
    else
      match called : callees current with
      | .error message => return ⟨.error message, fun _ bad => by cases bad⟩
      | .ok children =>
        let tail ← walk callees (children ++ pending) (current :: seen) (idx.add current)
        return ⟨tail.val, fun found hit => .visit ((idx.exact current) ▸ Bool.eq_false_iff.mpr known) called (tail.property found hit)⟩
partial_fixpoint

/-- Follow each distinct fact in source order, returning the first refused transfer. -/
def reachableFromRoots (roots : List α) (callees : α → Except String (List α)) : Except String (List α) :=
  ((walk callees roots [] .empty).getD default).val

variable {roots pending seen found : List α} {callees : α → Except String (List α)}

theorem reachableFromRoots_scan (returned : reachableFromRoots roots callees = .ok found) :
    Scan callees roots [] found := ((walk callees roots [] .empty).getD default).property found returned

private theorem Scan.exec (run : Scan callees pending seen found) (idx : Index seen) :
    ∃ out, walk callees pending seen idx = some out ∧ out.val = .ok found := by
  induction run with
  | finish => rw [walk]; exact ⟨_,rfl,rfl⟩
  | skip known _ ih =>
    obtain ⟨out,evaluated,hit⟩ := ih idx
    rw [walk]
    simp only [idx.exact,known, dite_true, evaluated]
    exact ⟨_,rfl,hit⟩
  | visit fresh expanded _ ih =>
    obtain ⟨out,evaluated,hit⟩ := ih (idx.add _)
    rw [walk]
    simp only [idx.exact,fresh, Bool.false_eq_true, dite_false, expanded, evaluated]
    split
    next _ bad => rw [expanded] at bad; contradiction
    next children called =>
      obtain rfl := Except.ok.inj (called.symm.trans expanded)
      simp only [evaluated]
      exact ⟨_,rfl,hit⟩

theorem result_of_scan (scan : Scan callees roots [] found) :
    reachableFromRoots roots callees = .ok found := by
  obtain ⟨out,run,hit⟩ := scan.exec Index.empty
  simpa [reachableFromRoots,run] using hit

/-- A finite path from a root along the actual selected calls. It may revisit a procedure. -/
inductive Reach {α : Type} (roots : List α) (callees : α → Except String (List α)) :
    α → Prop where
  | root (member : current ∈ roots) : Reach roots callees current
  | step (before : Reach roots callees current) (called : callees current = .ok children)
      (member : child ∈ children) : Reach roots callees child


omit [Hashable α] in
private theorem Scan.covered (run : Scan callees pending seen found) :
    ∀ i, i ∈ seen ∨ i ∈ pending → i ∈ found := by
  induction run with
  | finish =>
    intro i member
    simpa using member
  | skip known _ ih =>
    intro i member
    rcases member with prior | scheduled
    · exact ih _ (.inl prior)
    · rcases List.mem_cons.mp scheduled with rfl | later
      · exact ih _ (.inl (List.contains_iff_mem.mp known))
      · exact ih _ (.inr later)
  | visit _ _ _ ih =>
    intro i member
    rcases member with prior | scheduled
    · exact ih _ (.inl (List.mem_cons_of_mem _ prior))
    · rcases List.mem_cons.mp scheduled with rfl | later
      · exact ih _ (.inl List.mem_cons_self)
      · exact ih _ (.inr (List.mem_append.mpr (.inr later)))

omit [Hashable α] in
private theorem Scan.expanded (run : Scan callees pending seen found) :
    ∀ i ∈ found, i ∈ seen ∨ ∃ cs, callees i = .ok cs ∧ ∀ j ∈ cs, j ∈ found := by
  induction run with
  | finish =>
    intro i member
    exact .inl (by simpa using member)
  | skip _ _ ih => exact ih
  | visit _ called tail ih =>
    intro i member
    rcases ih i member with prior | checked
    · rcases List.mem_cons.mp prior with rfl | old
      · exact .inr ⟨_,called,fun j hj => tail.covered j (.inr (List.mem_append.mpr (.inl hj)))⟩
      · exact .inl old
    · exact .inr checked

omit [Hashable α] [LawfulBEq α] in
private theorem Scan.origins (run : Scan callees pending seen found)
    (scheduled : ∀ i ∈ pending, Reach roots callees i)
    (visited : ∀ i ∈ seen, Reach roots callees i) :
    ∀ i ∈ found, Reach roots callees i := by
  induction run with
  | finish => simpa using visited
  | skip _ _ ih => exact ih (fun i member => scheduled i (List.mem_cons_of_mem _ member)) visited
  | visit _ called _ ih =>
    have first := scheduled _ List.mem_cons_self
    apply ih
    · intro i member
      rcases List.mem_append.mp member with child | rest
      · exact .step first called child
      · exact scheduled i (List.mem_cons_of_mem _ rest)
    · intro i member
      rcases List.mem_cons.mp member with rfl | old
      · exact first
      · exact visited _ old

omit [Hashable α] in
private theorem Scan.no_duplicates (run : Scan callees pending seen found) (initial : seen.Nodup) :
    found.Nodup := by
  induction run with
  | finish => simpa [List.Nodup,List.pairwise_reverse,ne_comm] using initial
  | skip _ _ ih => exact ih initial
  | visit fresh _ _ ih =>
    apply ih
    exact List.nodup_cons.mpr ⟨fun mem => by rw [List.contains_iff_mem.mpr mem] at fresh; contradiction,initial⟩

/-- Every reachable fact occurs once and all its successors belong to the result. -/
theorem reachableFromRoots_exact (returned : reachableFromRoots roots callees = .ok found) :
    found.Nodup ∧ (∀ i, i ∈ found ↔ Reach roots callees i) ∧
      ∀ i ∈ found, ∃ cs, callees i = .ok cs ∧ ∀ j ∈ cs, j ∈ found := by
  have run := reachableFromRoots_scan returned
  have closed : ∀ i ∈ found, ∃ cs, callees i = .ok cs ∧ ∀ j ∈ cs, j ∈ found := by
    intro i hi
    simpa using run.expanded i hi
  refine ⟨run.no_duplicates (by simp),?_,closed⟩
  intro i
  constructor
  · apply run.origins (fun _ hi => .root hi) (by simp)
  · intro reachable
    induction reachable with
    | root mem => exact run.covered _ (.inr mem)
    | step _ called member ih =>
      obtain ⟨cs,actual,included⟩ := closed _ ih
      cases Except.ok.inj (called.symm.trans actual)
      exact included _ member

omit [Hashable α] in
/-- A finite successful closed set bounds the search, including across cycles. Each
    fresh visit removes one available fact. Repeated visits shorten the pending list. -/
private theorem finite_scan (permitted : List α)
    (closed : ∀ f ∈ permitted, ∃ cs, callees f = .ok cs ∧ ∀ c ∈ cs, c ∈ permitted)
    (available pending seen : List α)
    (covers : ∀ f ∈ permitted, f ∈ seen ∨ f ∈ available)
    (scheduled : ∀ f ∈ pending, f ∈ permitted) : ∃ out, Scan callees pending seen out := by
  cases pendingEq : pending with
  | nil => exact ⟨_,.finish⟩
  | cons f rest =>
    rw [pendingEq] at scheduled
    by_cases known : seen.contains f
    · obtain ⟨out,run⟩ := finite_scan permitted closed available rest seen covers
        (fun c hc => scheduled c (List.mem_cons_of_mem _ hc))
      exact ⟨out,.skip known run⟩
    · have hf := scheduled f List.mem_cons_self
      have present := (covers f hf).resolve_left (fun h => known (List.contains_iff_mem.mpr h))
      obtain ⟨cs,expanded,valid⟩ := closed f hf
      have remain : ∀ x ∈ permitted, x ∈ f :: seen ∨ x ∈ available.erase f := by
        intro x hx
        by_cases same : x = f
        · exact .inl (List.mem_cons.mpr (.inl same))
        · rcases covers x hx with prior | left
          · exact .inl (List.mem_cons_of_mem _ prior)
          · exact .inr ((List.mem_erase_of_ne same).mpr left)
      obtain ⟨out,run⟩ := finite_scan permitted closed (available.erase f) (cs ++ rest) (f :: seen) remain
        (fun x hx => (List.mem_append.mp hx).elim (valid x) (fun h => scheduled x (List.mem_cons_of_mem _ h)))
      exact ⟨out,.visit (Bool.eq_false_iff.mpr known) expanded run⟩
termination_by (available.length,pending.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp [pendingEq])
  · apply Prod.Lex.left
    rw [List.length_erase_of_mem present]
    have nonempty : 0 < available.length := List.length_pos_of_mem present
    omega

/-- The executable worklist accepts exactly when there is a finite assignment
    containing the roots and all their successful consequences. -/
theorem admits_iff_finite_solution :
    (∃ found, reachableFromRoots roots callees = .ok found) ↔
    ∃ allowed : List α, (∀ r ∈ roots, r ∈ allowed) ∧
      ∀ f ∈ allowed, ∃ cs, callees f = .ok cs ∧ ∀ c ∈ cs, c ∈ allowed := by
  constructor
  · rintro ⟨found,ok⟩
    obtain ⟨_,reach,closed⟩ := reachableFromRoots_exact ok
    exact ⟨found,fun r hr => (reach r).2 (.root hr),closed⟩
  · rintro ⟨allowed,seeds,closed⟩
    obtain ⟨found,scanned⟩ := finite_scan allowed closed allowed roots [] (fun _ h => .inr h) seeds
    obtain ⟨out,ran,value⟩ := scanned.exec .empty
    exact ⟨found,by simpa [reachableFromRoots,ran] using value⟩

end Vive.Analysis.Reachable
