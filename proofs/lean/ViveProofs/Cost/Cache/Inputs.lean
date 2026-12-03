-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Cache.Edits
import ViveProofs.Cost.Cache.Claims

/-! What a typed admission key records about direct calls. The first
    occurrence stores the callable header and its refusal flag; later
    occurrences share that observation. The worker also records the
    preservation claims needed by its sparse-table analysis. -/
namespace ViveProofs.Cost.Cache

open Vive.Core Admission
open Diagnostics.Cache (key)

def entry (c : Bodies) (n : String) := (header c.callees[n]!,c.withoutErr.contains n)

private abbrev Calls := List (Proc × Bool)

private def includeCall (c : Bodies) (calls : Calls) (ins : Instr) :=
  match Reads.target ins with
  | some n => if calls.any (·.1.name == n) then calls else entry c n :: calls
  | none => calls

private abbrev Acc := MProd Calls (List Ty)

private theorem projectLoop {f : Instr → Acc → Id (ForInStep Acc)}
    (step : ∀ i acc, ∃ next, f i acc = .yield next ∧ next.1 = includeCall c acc.1 i)
    (args : List Instr) (acc : Acc) : (forIn args acc f).run.1 = args.foldl (includeCall c) acc.1 := by
  induction args generalizing acc with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨n,e,v⟩ := step i acc
    rw [List.forIn_cons,e,List.foldl_cons,←v]
    exact ih n

theorem calls_listed (c : Bodies) (b : Body) :
    (key c b).calls = b.code.toList.foldl (includeCall c) [] := by
  simp [key,inputs,Id.run,-List.map_append,-Array.foldl_toList]
  rw [←Array.forIn_toList]
  apply projectLoop (c := c) (args := b.code.toList) (acc := ⟨[],(b.decl.slots ++ b.scope.slots).map (·.ty)⟩)
  intro i acc
  split
  · split <;> exact ⟨_,rfl,by simp [includeCall,Reads.target,Reads.name,entry, *]⟩
  · refine ⟨_,rfl,?_⟩
    cases i <;> try rfl
    case step op y n bad => cases op <;> first | rfl | exact False.elim (bad _ _ _ _ _ _ rfl)

def Aligned (c : Bodies) (code : Array Instr) :=
  ∀ ins ∈ code, ∀ n, Reads.target ins = some n → (c.callees[n]!).name = n

private def Fixed (c : Bodies) (xs : Calls) := ∀ x ∈ xs, x = entry c x.1.name

private theorem added (fix_ : Fixed c xs) (align : ∀ n, Reads.target ins = some n → (c.callees[n]!).name = n) :
    Fixed c (includeCall c xs ins) := by
  unfold includeCall
  split <;> try exact fix_
  rename_i n hit
  split <;> try exact fix_
  intro x mem
  rcases List.mem_cons.mp mem with rfl | rest
  · have e : (entry c n).1.name = n := align n hit
    rw [e]
  · exact fix_ _ rest

private theorem includes (mem : x ∈ xs) : x ∈ includeCall c xs ins := by
  unfold includeCall
  split <;> try exact mem
  split <;> first | exact mem | exact List.mem_cons_of_mem _ mem

private theorem now (fix_ : Fixed c xs) (hit : Reads.target ins = some n) : entry c n ∈ includeCall c xs ins := by
  simp only [includeCall,hit]
  split
  · rename_i seen
    obtain ⟨x,mem,e⟩ := List.any_eq_true.mp seen
    have fixed_ := fix_ x mem
    rw [eq_of_beq e] at fixed_
    rw [←fixed_]; exact mem
  · exact List.mem_cons_self

private theorem gather (items : List Instr) (valid : ∀ ins ∈ items, ∀ n, Reads.target ins = some n → (c.callees[n]!).name = n)
    (initial : Fixed c xs) : let all := items.foldl (includeCall c) xs
    Fixed c all ∧ ∀ n, entry c n ∈ xs ∨ (∃ i ∈ items, Reads.target i = some n) → entry c n ∈ all := by
  induction items generalizing xs with
  | nil => exact ⟨initial,fun _ ok => by simpa using ok⟩
  | cons i items ih =>
    obtain ⟨fixed_,covers⟩ := ih (fun ins m => valid ins (List.mem_cons_of_mem _ m))
      (added initial (valid i List.mem_cons_self))
    refine ⟨fixed_,fun n ok => covers n ?_⟩
    rcases ok with earlier | ⟨u,m,h⟩
    · exact .inl (includes earlier)
    rcases List.mem_cons.mp m with rfl | rest
    · exact .inl (now initial h)
    · exact .inr ⟨u,rest,h⟩

private theorem inventory (valid : Aligned c b.code) : Fixed c (key c b).calls ∧
    ∀ ins ∈ b.code, ∀ n, Reads.target ins = some n → entry c n ∈ (key c b).calls := by
  rw [calls_listed]
  obtain ⟨ok,has⟩ := gather b.code.toList (fun _ m => valid _ (Array.mem_toList_iff.mp m)) (by simp [Fixed] : Fixed c [])
  exact ⟨ok,fun ins mem n hit => has n (.inr ⟨ins,Array.mem_toList_iff.mpr mem,hit⟩)⟩

/-- Recover a directly called signature and its ordinary exit policy
    from the stored key, including duplicate occurrences in the code. -/
theorem same_call (left : Aligned a x.code) (right : Aligned b y.code)
    (same : (key a x).calls = (key b y).calls)
    (mem : ins ∈ x.code) (hit : Reads.target ins = some n) : entry a n = entry b n := by
  have name : (entry a n).1.name = n := left _ mem _ hit
  have seen := (inventory left).2 _ mem _ hit
  rw [same] at seen
  have src := (inventory right).1 _ seen
  rw [name] at src
  exact src

private theorem suffix (items : List Instr) (acc : Calls) :
    ∃ s, items.foldl (includeCall c) acc = s ++ acc := by
  induction items generalizing acc with
  | nil => exact ⟨[],rfl⟩
  | cons i rest ih =>
    rw [List.foldl_cons]
    obtain ⟨s,e⟩ := ih (includeCall c acc i)
    rw [e]
    unfold includeCall
    split <;> try exact ⟨s,rfl⟩
    rename_i n _
    split
    · exact ⟨s,rfl⟩
    · exact ⟨s ++ [entry c n],by simp⟩

private theorem previous (items : List Instr) (h : items.foldl (includeCall a) x = items.foldl (includeCall b) y)
    (len : x.length = y.length) : x = y := by
  obtain ⟨s,e⟩ := suffix (c := a) items x
  obtain ⟨t,r⟩ := suffix (c := b) items y
  rw [e,r] at h
  have same := congrArg List.length h
  simp only [List.length_append,len] at same
  exact List.append_inj_right h (Nat.add_right_cancel same)

private theorem recover (items : List Instr) (acc : Calls)
    (before : ∀ e ∈ acc, e.1.name ≠ n) (unique_ : ∀ m, (entry a m).1.name = n → m = n)
    (h : items.foldl (includeCall a) acc = items.foldl (includeCall b) acc)
    (mem : i ∈ items) (target : Reads.target i = some n) : entry a n = entry b n := by
  induction items generalizing acc with
  | nil => contradiction
  | cons v vs ih =>
    rw [List.foldl_cons,List.foldl_cons] at h
    by_cases current : Reads.target v = some n
    · have absent : acc.any (·.1.name == n) = false := by simpa [List.any_eq_false] using before
      simp only [includeCall,current,absent,Bool.false_eq_true,↓reduceIte] at h
      exact List.cons.inj (previous _ h rfl) |>.1
    have member : i ∈ vs := (List.mem_cons.mp mem).resolve_left fun same => current (same ▸ target)
    let next := includeCall a acc v
    have no : ∀ e ∈ next, e.1.name ≠ n := by
      unfold next includeCall
      split <;> try exact before
      rename_i m hit
      split <;> try exact before
      intro e member_
      rcases List.mem_cons.mp member_ with rfl | rest
      · intro same
        exact current ((unique_ m same) ▸ hit)
      · exact before _ rest
    have eq : next = includeCall b acc v := by
      refine previous vs h ?_
      unfold next includeCall
      split <;> try rfl
      split <;> rfl
    rw [←eq] at h
    exact ih next no h member

/-- Even an unresolved call can be recognized by its first occurrence.
    The index returns an empty name on a missing declaration, so it
    cannot conceal the first request for a distinct, nonempty name. -/
theorem requested (id_ : ∀ m, (entry a m).1.name = n → m = n)
    (code : x.code = y.code) (same : (key a x).calls = (key b y).calls)
    (mem : ins ∈ x.code) (hit : Reads.target ins = some n) : entry a n = entry b n := by
  rw [calls_listed,calls_listed,←code] at same
  exact recover _ [] (by simp) id_ same (Array.mem_toList_iff.mpr mem) hit

def Planned (b : Body) := b.needs = [] ∨ b.needs = CallFrame.demands b.code

theorem planned (callees flags b) : Planned (Body.elaborate callees flags b) := by
  unfold Planned Body.elaborate
  split <;> dsimp <;> split <;> simp

theorem earlier_planned (old : Earlier j n b) : Planned b := by
  obtain ⟨d,_,_,hit⟩ := old
  unfold Diagnostics.Cache.body at hit
  cases e : resolveBody _ _ _ _ <;> rw [e] at hit
  · contradiction
  · cases Except.ok.inj hit; exact planned _ _ _

theorem demand_eq (c : Bodies) (plan : Planned x) :
    (key c x).preserved = CallFrame.projected (c.plan x) (CallFrame.demands x.code) := by
  change CallFrame.projected _ x.needs = _
  rcases plan with empty | actual
  · have p : c.plan x = {} := by simp [Bodies.plan,empty]
    simp [p,empty,CallFrame.projected,Std.HashSet.contains_empty]
  · rw [actual]

theorem key_choices (left : Aligned a x.code) (right : Aligned b y.code) (old : Planned x) (new : Planned y)
    (same : (key a x).calls = (key b y).calls) (claims : (key a x).preserved = (key b y).preserved)
    (code : x.code = y.code) (input : x.input = y.input) :
    Policy.choices x.input x.code a.withoutErr (a.plan x) = Policy.choices y.input y.code b.withoutErr (b.plan y) := by
  rw [demand_eq _ old,demand_eq _ new,←code] at claims
  rw [←code,←input]
  apply Policy.choices_eq claims
  intro name ts args yes no mem
  exact congrArg Prod.snd (same_call left right same mem rfl)

end ViveProofs.Cost.Cache
