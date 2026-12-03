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
