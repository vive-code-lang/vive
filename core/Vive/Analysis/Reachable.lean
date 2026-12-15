-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold
import Vive.Analysis.Reachable.Indexed

/-! Discovery order, closure and refusal of the reachability fold. -/
namespace Vive.Analysis.Reachable
open Fold

variable {α β σ : Type} [BEq α] [Hashable α]
variable [LawfulBEq α] {roots pending seen found : List α} {callees : α → Except String (List α)}
  {inspect : α → β} {getCalls : β → Except String (List α)} {add : σ → β → σ} {start : σ}

def Collected.Matches (out : Collected α σ) (inspect : α → β) (add : σ → β → σ) (start : σ) (order : List α) :=
  (∀ x, out.members.contains x = order.contains x) ∧ out.value = (order.map inspect).foldl add start

private theorem Collected.Matches.lookup (prior : (Collected.mk idx acc).Matches inspect add start seen.reverse)
    (a : α) : idx.contains a = seen.contains a := by simpa using prior.1 a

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
    dsimp only at hit
    rw [prior.lookup] at hit
    cases status : seen.contains a <;> simp only [status,Bool.false_eq_true,↓reduceIte] at hit
    · split at hit
      · cases hit
      · rename_i children called
        obtain ⟨order,scan,state⟩ := ih _ _ _ _ hit (a :: seen) out (extend prior a) rfl
        exact ⟨order,.visit status called scan,state⟩
    · obtain ⟨order,scan,state⟩ := ih _ _ _ _ hit seen out prior rfl
      exact ⟨order,.skip status scan,state⟩

private theorem Scan.exec (run : Scan (getCalls ∘ inspect) pending seen found)
    (prior : (Collected.mk idx acc).Matches inspect add start seen.reverse) :
    ∃ out, walk inspect getCalls add pending idx acc = some (.ok out) ∧ out.Matches inspect add start found := by
  induction run generalizing idx acc with
  | finish => rw [walk]; exact ⟨_,rfl,prior⟩
  | skip known _ ih =>
    rw [walk,prior.lookup,if_pos known]
    exact ih prior
  | @visit a _ _ _ _ fresh expanded _ ih =>
    dsimp only [Function.comp_apply] at expanded
    rw [walk,prior.lookup,if_neg (Bool.eq_false_iff.mp fresh)]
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

omit [Hashable α] in
private theorem Scan.covered (run : Scan callees pending seen found) :
    ∀ i, i ∈ seen ∨ i ∈ pending → i ∈ found := by
  induction run
  case finish => simp
  all_goals
    rename_i ih
    intro i member
    apply ih
    simp only [List.mem_cons] at member
    rcases member with old | rfl | later <;> simp_all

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
        · simp [same]
        · simpa [same,List.mem_erase_of_ne same] using covers x hx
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

/-- Every cached fact was inspected with the same transfer. All its
    successors are in the cache, including those on recursive paths. -/
def Closed (next : α → Except String (List α)) (cache : Std.HashSet α) : Prop :=
  ∀ x ∈ cache.toList, ∃ cs, next x = .ok cs ∧ ∀ c ∈ cs, c ∈ cache.toList

private theorem prior (cache : Std.HashSet α) :
    (Collected.mk cache ()).Matches id (fun _ _ => ()) () cache.toList.reverse := by
  constructor
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem,List.mem_reverse,Std.HashSet.mem_toList,Std.HashSet.mem_iff_contains]
  · exact Subsingleton.elim _ _

theorem extendFromRoots_closed (start : Closed callees cache)
    (ok : extendFromRoots roots callees cache = .ok next) :
    Closed callees next ∧ roots ⊆ next.toList := by
  unfold extendFromRoots at ok
  cases ran : walk id callees (fun _ _ => ()) roots cache () with
  | none => rw [ran] at ok; contradiction
  | some result =>
    cases result with
    | error => rw [ran] at ok; contradiction
    | ok out =>
      rw [ran] at ok
      cases Except.ok.inj ok
      obtain ⟨order,scan,state⟩ := walk_scan ran (prior cache)
      have member (x : α) : x ∈ order ↔ x ∈ out.members.toList := by
        rw [Std.HashSet.mem_toList,Std.HashSet.mem_iff_contains,state.1,List.contains_iff_mem]
      refine ⟨?_, fun x h => (member x).mp (scan.covered x (.inr h))⟩
      intro x h
      rcases scan.expanded x ((member x).mpr h) with old | ⟨cs,read,all⟩
      · obtain ⟨cs,read,all⟩ := start x old
        exact ⟨cs,read,fun c hc => (member c).mp (scan.covered c (.inl (all c hc)))⟩
      · exact ⟨cs,read,fun c hc => (member c).mp (all c hc)⟩

/-- Starting with a closed set preserves exactly the successful traversals. -/
theorem extendFromRoots_iff (start : Closed callees cache) :
    (∃ next, extendFromRoots roots callees cache = .ok next) ↔
      ∃ found, reachableFromRoots roots callees = .ok found := by
  rw [admits_iff_finite_solution]
  constructor
  · rintro ⟨out,ok⟩
    obtain ⟨closed,roots⟩ := extendFromRoots_closed start ok
    exact ⟨out.toList,roots,closed⟩
  · rintro ⟨allowed,seeds,closed⟩
    obtain ⟨found,run⟩ := finite_scan allowed closed allowed roots cache.toList (fun _ h => .inr h) seeds
    obtain ⟨out,ran,_⟩ := Scan.exec (inspect := id) (getCalls := callees) run (prior cache)
    exact ⟨out.members,by rw [extendFromRoots,ran]; rfl⟩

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
    simp only [walk.eq_2,prior.lookup,if_pos known]
    exact ih same prior
  | @visit a _ _ _ _ fresh expanded rest ih =>
    have visited := same a (rest.covered _ (.inl List.mem_cons_self))
    dsimp only [Function.comp_apply] at expanded
    simp only [walk.eq_2,prior.lookup,if_neg (Bool.eq_false_iff.mp fresh),visited,expanded]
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
    rw [walk,prior.lookup,if_neg (Bool.eq_false_iff.mp fresh)]
    dsimp only [Function.comp_apply] at why
    simp [why]
  | skip known _ ih =>
    rw [walk,prior.lookup,if_pos known]
    exact ih prior
  | visit fresh called _ ih =>
    rw [walk,prior.lookup,if_neg (Bool.eq_false_iff.mp fresh)]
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

variable {γ : Type} [Adjacency γ α]

/-- A finite adjacency index realizes the general fold. -/
private theorem walk_index (deps : γ) (seen : Std.HashSet α) (todo : List α) :
    Fold.walk id (fun v => .ok (Adjacency.next deps v).reverse) (fun _ _ => ()) todo seen () =
      some (.ok ⟨visit deps seen todo,()⟩) := by
  induction seen,todo using visit.induct deps with
  | case1 => rw [Fold.walk,visit]
  | case2 seen v todo known ih => rw [Fold.walk,visit,if_pos known,if_pos known]; exact ih
  | case3 seen v todo fresh ih =>
    rw [Fold.walk,visit,if_neg fresh,if_neg fresh]
    simpa only [List.reverseAux_eq] using ih

/-- A path starts at any key satisfying the seed predicate. -/
inductive Path (deps : γ) (seed : α → Prop) : α → Prop
  | start : seed x → Path deps seed x
  | follow : Path deps seed x → y ∈ Adjacency.next deps x → Path deps seed y

/-- With no prior visits, the resulting set is exactly the graph closure. -/
theorem visit_exact (deps : γ) (roots : List α) (v : α) :
    (visit deps {} roots).contains v ↔ Path deps (· ∈ roots) v := by
  have ran : foldFromRoots roots id (fun k => .ok (Adjacency.next deps k).reverse) (fun _ _ => ()) () =
      .ok ⟨visit deps {} roots,()⟩ := by rw [foldFromRoots,walk_index]; rfl
  obtain ⟨order,ok,state⟩ := foldFromRoots_order ran
  rw [state.1 v,List.contains_iff_mem,(reachableFromRoots_exact ok).2.1 v]
  constructor <;> intro h
  · induction h with
    | root mem => exact .start mem
    | step _ called link ih => exact .follow ih (List.mem_reverse.mp ((Except.ok.inj called).symm ▸ link))
  · induction h with
    | start mem => exact .root mem
    | follow _ link ih => exact .step ih rfl (List.mem_reverse.mpr link)

end Vive.Analysis.Reachable
