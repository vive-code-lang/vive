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

/-- A failed traversal records distinct inspection order through the first
    refused transfer. Repeated contexts are skipped by the same membership
    test as a successful scan. -/
inductive Refusal {α : Type} [BEq α] (next : α → Except String (List α)) :
    List α → List α → List α → α → String → Prop
  | stop (fresh : seen.contains x = false) (why : next x = .error message) :
      Refusal next (x::pending) seen (x::seen).reverse x message
  | skip (known : seen.contains x = true) (tail : Refusal next pending seen tried culprit message) :
      Refusal next (x::pending) seen tried culprit message
  | visit (fresh : seen.contains x = false) (called : next x = .ok children)
      (tail : Refusal next (children ++ pending) (x :: seen) tried culprit message) :
      Refusal next (x::pending) seen tried culprit message

variable {α β σ : Type} [BEq α] [Hashable α]

/-- The visited facts and the value assembled in discovery order. -/
structure Collected (α σ : Type) [BEq α] [Hashable α] where
  members : Std.HashSet α
  value : σ

@[specialize inspect add] private def walk (inspect : α → β) (callees : β → Except String (List α))
    (add : σ → β → σ) (pending : List α) (seen : Std.HashSet α) (value : σ) :
    Option (Except String (Collected α σ)) :=
  match pending with
  | [] => some (.ok ⟨seen,value⟩)
  | current :: pending =>
    if seen.contains current then walk inspect callees add pending seen value
    else
      let row := inspect current
      match callees row with
      | .error message => some (.error message)
      | .ok children => walk inspect callees add (children ++ pending) (seen.insert current) (add value row)
partial_fixpoint

/-- Inspect a fact once, using that row both to schedule children and to extend the result. -/
@[inline] def foldFromRoots (roots : List α) (inspect : α → β) (callees : β → Except String (List α))
    (add : σ → β → σ) (start : σ) : Except String (Collected α σ) :=
  (walk inspect callees add roots {} start).getD (.error "")

/-- Follow each distinct fact in source order, returning the first refused transfer. -/
def reachableFromRoots [LawfulBEq α] (roots : List α) (callees : α → Except String (List α)) : Except String (List α) := do
  let found ← foldFromRoots roots id callees (fun l a => a :: l) []
  return found.value.reverse

variable [LawfulBEq α] {roots pending seen found : List α} {callees : α → Except String (List α)}
  {inspect : α → β} {getCalls : β → Except String (List α)} {add : σ → β → σ} {start : σ}

def Collected.Matches (out : Collected α σ) (inspect : α → β) (add : σ → β → σ) (start : σ) (order : List α) :=
  (∀ x, out.members.contains x = order.contains x) ∧ out.value = (order.map inspect).foldl add start

private theorem empty : (Collected.mk {} start).Matches inspect add start [] := by simp [Collected.Matches]

private theorem extend (match_ : (Collected.mk index acc).Matches inspect add start seen.reverse) (a : α) :
    (Collected.mk (index.insert a) (add acc (inspect a))).Matches inspect add start (a :: seen).reverse := by
  obtain ⟨same,eq⟩ := match_
  constructor
  · intro x
    by_cases h : a = x
    · subst a; simp
    · simp [Std.HashSet.contains_insert, same, h, Ne.symm h]
  · dsimp only at eq
    simp [eq]

private theorem walk_scan (ran : walk inspect getCalls add pending idx acc = some (.ok out))
    (prefix_ : (Collected.mk idx acc).Matches inspect add start seen.reverse) :
    ∃ order, Scan (getCalls ∘ inspect) pending seen order ∧ out.Matches inspect add start order := by
  let motive := fun (work : List α) (index : Std.HashSet α) (value : σ) (r : Except String (Collected α σ)) =>
    ∀ seen out, (Collected.mk index value).Matches inspect add start seen.reverse → r = .ok out →
      ∃ order, Scan (getCalls ∘ inspect) work seen order ∧ out.Matches inspect add start order
  refine walk.partial_correctness inspect getCalls add motive ?_ _ _ _ _ ran seen out prefix_ rfl
  intro next ih work index value r hit seen out prior eq
  subst r
  cases work with
  | nil => cases hit; exact ⟨_,.finish,prior⟩
  | cons a pending =>
    have mem : index.contains a = seen.contains a := by simpa using prior.1 a
    dsimp only at hit
    split at hit
    · rename_i known
      obtain ⟨order,scan,state⟩ := ih _ _ _ _ hit seen out prior rfl
      exact ⟨order,.skip (mem ▸ known) scan,state⟩
    · rename_i fresh
      split at hit
      · cases hit
      · rename_i children called
        obtain ⟨order,scan,state⟩ := ih _ _ _ _ hit (a :: seen) out (extend prior a) rfl
        exact ⟨order,.visit (mem ▸ Bool.eq_false_iff.mpr fresh) called scan,state⟩

private theorem Scan.exec (run : Scan (getCalls ∘ inspect) pending seen found)
    (prior : (Collected.mk idx acc).Matches inspect add start seen.reverse) :
    ∃ out, walk inspect getCalls add pending idx acc = some (.ok out) ∧ out.Matches inspect add start found := by
  induction run generalizing idx acc with
  | finish => rw [walk]; exact ⟨_,rfl,prior⟩
  | skip known _ ih =>
    rw [walk, if_pos (by simpa [prior.1] using known)]
    exact ih prior
  | @visit a _ _ _ _ fresh expanded _ ih =>
    have absent : ¬idx.contains a := by simpa [prior.1] using fresh
    dsimp only [Function.comp_apply] at expanded
    rw [walk,if_neg absent]
    simp only [expanded]
    exact ih (extend prior a)

private theorem fold_scan (hit : foldFromRoots roots inspect getCalls add start = .ok out) :
    ∃ order, Scan (getCalls ∘ inspect) roots [] order ∧ out.Matches inspect add start order := by
  unfold foldFromRoots at hit
  cases ran : walk inspect getCalls add roots {} start with
  | none => simp [ran] at hit
  | some r =>
    simp only [ran,Option.getD_some] at hit
    exact walk_scan (hit ▸ ran) empty

private theorem fold_exec (scan : Scan (getCalls ∘ inspect) roots [] found) :
    ∃ out, foldFromRoots roots inspect getCalls add start = .ok out ∧ out.Matches inspect add start found := by
  obtain ⟨out,ran,shape⟩ := scan.exec (add := add) (start := start) empty
  exact ⟨out,by simp [foldFromRoots,ran],shape⟩

omit [LawfulBEq α] in
private theorem keys (out : Collected α (List α)) (h : out.Matches id (fun l a => a :: l) [] order) :
    out.value.reverse = order := by
  rw [h.2,List.map_id,List.foldl_eq_foldr_reverse]
  simp

theorem reachableFromRoots_scan (returned : reachableFromRoots roots callees = .ok found) :
    Scan callees roots [] found := by
  unfold reachableFromRoots at returned
  cases ran : foldFromRoots roots id callees (fun l a => a :: l) [] with
  | error e => rw [ran] at returned; contradiction
  | ok out =>
    obtain ⟨order,scan,state⟩ := fold_scan ran
    rw [ran] at returned
    cases Except.ok.inj returned
    rw [keys out state]
    exact scan

theorem result_of_scan (scan : Scan callees roots [] found) :
    reachableFromRoots roots callees = .ok found := by
  obtain ⟨out,run,state⟩ := fold_exec (inspect := id) (getCalls := callees)
    (add := fun l a => a :: l) (start := []) scan
  unfold reachableFromRoots
  rw [run]
  exact congrArg Except.ok (keys out state)

/-- A successful traversal assembles exactly the rows found by the ordered worklist. -/
theorem foldFromRoots_order (ran : foldFromRoots roots inspect getCalls add start = .ok out) :
    ∃ order, reachableFromRoots roots (getCalls ∘ inspect) = .ok order ∧ out.Matches inspect add start order := by
  obtain ⟨order,scan,state⟩ := fold_scan ran
  exact ⟨order,result_of_scan scan,state⟩

theorem foldFromRoots_of_order (ran : reachableFromRoots roots (getCalls ∘ inspect) = .ok found) :
    ∃ out, foldFromRoots roots inspect getCalls add start = .ok out ∧ out.Matches inspect add start found :=
  fold_exec (reachableFromRoots_scan ran)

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
    exact ⟨found,result_of_scan scanned⟩

omit [Hashable α] in
theorem Scan.transport {next : α → Except String (List α)} (run : Scan callees pending seen found)
    (same : ∀ a ∈ found, ∀ xs, callees a = .ok xs → next a = .ok xs) : Scan next pending seen found := by
  induction run with
  | finish => exact .finish
  | skip known _ ih => exact .skip known (ih same)
  | visit fresh hit rest ih =>
    exact .visit fresh (same _ (rest.covered _ (.inl List.mem_cons_self)) _ hit) (ih same)

theorem reachableFromRoots_transport (ran : reachableFromRoots roots callees = .ok found)
    (same : ∀ a ∈ found, ∀ xs, callees a = .ok xs → next a = .ok xs) : reachableFromRoots roots next = .ok found :=
  result_of_scan ((reachableFromRoots_scan ran).transport same)

omit [Hashable α] in
theorem Scan.rename [BEq β] [LawfulBEq β] (f : α → β) {next : β → Except String (List β)}
    (run : Scan callees pending seen found) (one : ∀ a ∈ found, ∀ b ∈ found, f a = f b → a = b)
    (edges : ∀ a ∈ found, ∀ xs, callees a = .ok xs → next (f a) = .ok (xs.map f)) :
    Scan next (pending.map f) (seen.map f) (found.map f) := by
  induction run with
  | finish => rw [List.map_reverse]; exact .finish
  | @skip _ a _ _ old rest ih =>
    exact .skip (by simpa using List.mem_map.mpr ⟨_,List.contains_iff_mem.mp old,rfl⟩) (ih one edges)
  | @visit seen a cs todo found fresh got rest ih =>
    have m := rest.covered _ (.inl List.mem_cons_self)
    have out := ih one edges
    rw [List.map_append,List.map_cons] at out
    refine .visit ?_ (edges _ m _ got) out
    apply Bool.eq_false_iff.mpr
    intro present
    obtain ⟨b,seen_,same⟩ := List.mem_map.mp (List.contains_iff_mem.mp present)
    have eq := one _ (rest.covered _ (.inl (List.mem_cons_of_mem _ seen_))) _ m same
    exact Bool.eq_false_iff.mp fresh (List.contains_iff_mem.mpr (eq ▸ seen_))

/-- An injective renaming on the visited set preserves traversal order.
    It suffices to translate the children of those visited nodes. -/
theorem reachableFromRoots_rename [BEq β] [LawfulBEq β] [Hashable β] (f : α → β)
    {next : β → Except String (List β)} (ran : reachableFromRoots roots callees = .ok found)
    (one : ∀ a ∈ found, ∀ b ∈ found, f a = f b → a = b)
    (edges : ∀ a ∈ found, ∀ xs, callees a = .ok xs → next (f a) = .ok (xs.map f)) :
    reachableFromRoots (roots.map f) next = .ok (found.map f) :=
  result_of_scan ((reachableFromRoots_scan ran).rename f one edges)

private theorem Scan.replay {other : α → β} (run : Scan (getCalls ∘ inspect) pending seen found)
    (same : ∀ x ∈ found, other x = inspect x)
    (prior : (Collected.mk idx acc).Matches inspect add start seen.reverse) :
    walk other getCalls add pending idx acc = walk inspect getCalls add pending idx acc := by
  induction run generalizing idx acc with
  | finish => rw [walk,walk]
  | skip known _ ih =>
    conv => lhs; rw [walk,if_pos (by simpa [prior.1] using known)]
    conv => rhs; rw [walk,if_pos (by simpa [prior.1] using known)]
    exact ih same prior
  | @visit a _ _ _ _ fresh expanded rest ih =>
    have absent : ¬idx.contains a := by simpa [prior.1] using fresh
    have visited := same a (rest.covered _ (.inl List.mem_cons_self))
    dsimp only [Function.comp_apply] at expanded
    conv => lhs; rw [walk,if_neg absent]
    conv => rhs; rw [walk,if_neg absent]
    simp only [visited,expanded]
    exact ih same (extend prior a)

/-- Once a traversal succeeds, the rows at its recorded names determine
    the complete state, including the table and the discovery order. -/
theorem foldFromRoots_replay {other : α → β} (ran : foldFromRoots roots inspect getCalls add start = .ok out)
    (same : ∀ x ∈ out.members, other x = inspect x) : foldFromRoots roots other getCalls add start = .ok out := by
  obtain ⟨order,scan,h,_⟩ := fold_scan ran
  have reached : ∀ x ∈ order, other x = inspect x := fun x m => same x (by simpa [Std.HashSet.mem_iff_contains,h] using m)
  unfold foldFromRoots
  rw [scan.replay (start := start) reached empty]
  exact ran

private theorem Refusal.exec (failed : Refusal (getCalls ∘ inspect) pending seen tried culprit message)
    (prior : (Collected.mk idx acc).Matches inspect add start seen.reverse) :
    walk inspect getCalls add pending idx acc = some (.error message) := by
  induction failed generalizing idx acc with
  | stop fresh why =>
    rw [walk,if_neg (by simpa [prior.1] using fresh)]
    dsimp only [Function.comp_apply] at why
    simp only [why]
  | skip known _ ih =>
    rw [walk,if_pos (by simpa [prior.1] using known)]
    exact ih prior
  | visit fresh called _ ih =>
    rw [walk,if_neg (by simpa [prior.1] using fresh)]
    dsimp only [Function.comp_apply] at called
    simp only [called]
    exact ih (extend prior _)

theorem fold_refused (failed : Refusal (getCalls ∘ inspect) roots [] tried culprit message) :
    foldFromRoots roots inspect getCalls add start = .error message := by
  have run := failed.exec (add := add) (start := start) empty
  simp only [foldFromRoots,run,Option.getD_some]

theorem result_of_refusal (failed : Refusal callees roots [] tried culprit message) :
    reachableFromRoots roots callees = .error message := by
  unfold reachableFromRoots
  rw [fold_refused (inspect := id) failed]
  rfl

omit [Hashable α] [LawfulBEq α] in
theorem Refusal.first (failed : Refusal callees pending seen tried culprit message)
    (complete : ∀ i ∈ seen, ∃ cs, callees i = .ok cs) :
    ∃ prior, tried = prior ++ [culprit] ∧ (∀ i ∈ prior, ∃ cs, callees i = .ok cs) ∧ callees culprit = .error message := by
  induction failed with
  | stop _ why => exact ⟨_,List.reverse_cons,by simpa using complete,why⟩
  | skip _ _ ih => exact ih complete
  | visit _ called _ ih => exact ih (List.forall_mem_cons.mpr ⟨⟨_,called⟩,complete⟩)

omit [Hashable α] [LawfulBEq α] in
theorem Scan.precedes (run : Scan callees pending seen found) : seen.reverse <+: found := by
  induction run with
  | finish => exact ⟨[],List.append_nil _⟩
  | skip _ _ ih => exact ih
  | visit _ _ _ ih => rw [List.reverse_cons] at ih; exact (List.prefix_append ..).trans ih

/-- Continue the discovery after a failed transfer by treating it as a
    sink. This graph gives a finite comparison order for a failing scan. -/
def withSinks (next : α → Except String (List α)) (x : α) : Except String (List α) :=
  .ok ((next x).toOption.getD [])

theorem sinks (allowed : List α) (seed : roots ⊆ allowed)
    (closed : ∀ i ∈ allowed, ∀ cs, callees i = .ok cs → cs ⊆ allowed) :
    ∃ xs, reachableFromRoots roots (withSinks callees) = .ok xs := by
  apply admits_iff_finite_solution.mpr
  refine ⟨allowed,fun _ m => seed m,fun i h => ?_⟩
  unfold withSinks
  cases hit : callees i
  · exact ⟨_,rfl,by simp [Except.toOption]⟩
  · exact ⟨_,rfl,fun _ m => closed _ h _ hit m⟩

omit [BEq α] [Hashable α] [LawfulBEq α] in
theorem sinks_reach (path : Reach roots (withSinks callees) x) : Reach roots callees x := by
  induction path with
  | root m => exact .root m
  | @step i cs j _ called member ih =>
    unfold withSinks at called
    cases h : callees i <;> rw [h] at called
    · cases Except.ok.inj called; contradiction
    cases Except.ok.inj called
    exact .step ih h member

end Vive.Analysis.Reachable
