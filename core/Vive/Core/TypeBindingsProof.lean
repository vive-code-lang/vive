-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeBindings

/-! Declarative matching for the actual type-argument collector. A
    solution substitutes simultaneously into the open type. Inference
    extends its seed without shadowing and every assignment it records
    is forced by every solution compatible with that seed. -/
namespace Vive.Core.TypeBindings

/-- The tuple reader is the left-to-right fold on the common prefix.
    It stops at the same first conflict as the zipped implementation. -/
theorem tuple_fold (patterns actuals : List Ty) (seed) :
    collectMany seed patterns actuals =
      (patterns.zip actuals).foldlM (fun bs (p,a) => collect bs p a) seed := by
  induction patterns generalizing actuals seed with
  | nil => rfl
  | cons p ps ih =>
    cases actuals with
    | nil => rfl
    | cons a as_ =>
      dsimp only [collectMany]
      simp only [List.zip_cons_cons, List.foldlM_cons, ih]

def Extends (base extra : Env) := ∀ n x, base.lookup n = some x → extra.lookup n = some x

theorem Extends.refl (e : Env) : Extends e e := fun _ _ h => h

theorem Extends.trans (a : Extends x y) (b : Extends y z) : Extends x z := fun n t h => b n t (a n t h)

/-- Unbound variables denote themselves under simultaneous substitution. -/
def Agrees (solution seed : Env) := ∀ n x, seed.lookup n = some x → (Ty.var n).subst solution = x

theorem Agrees.empty (solution : Env) : Agrees solution [] := by simp [Agrees]

def Solved (view : Env → α) (solution seed : Env) (run : Except Conflict Env) :=
  ∃ out, run = .ok out ∧ Extends seed out ∧ Agrees solution out ∧
    ∀ more, Extends out more → view more = view solution

private theorem added (sol : Env) (hit : seed.lookup n = none) (agree : Agrees sol seed) :
    Extends seed ((n,(Ty.var n).subst sol)::seed) ∧ Agrees sol ((n,(Ty.var n).subst sol)::seed) := by
  constructor
  · intro m x s
    by_cases eq : m = n
    · subst m; rw [hit] at s; contradiction
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,s]
  · intro m x s
    by_cases eq : m = n
    · subst m
      rw [List.lookup_cons_self] at s
      exact Option.some.inj s
    exact agree _ _ (by simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using s)

private theorem variable_ (agree : Agrees sol seed) :
    Solved ((Ty.var n).subst) sol seed (bindParameter seed n ((Ty.var n).subst sol)) := by
  let x := (Ty.var n).subst sol
  have bound (bs : Env) (hit : bs.lookup n = some x) :
      ∀ more, Extends bs more → (Ty.var n).subst more = x := by
    intro more ext
    simp only [Ty.subst,ext _ _ hit,Option.getD_some]
  cases e : seed.lookup n with
  | none =>
    obtain ⟨ext,ok⟩ := added sol e agree
    exact ⟨_,by simp [pure,Except.pure,bind,Except.bind,bindParameter,e],ext,ok,bound _ List.lookup_cons_self⟩
  | some old =>
    have yes : x = old := agree _ _ e
    cases yes
    exact ⟨seed,by simp [pure,Except.pure,bind,Except.bind,bindParameter,e,x],.refl _,agree,bound _ e⟩

def substTuple (types : List Ty) (bs : Env) := types.map (·.subst bs)

private def All (sol : Env) (t : Ty) :=
  ∀ seed, Agrees sol seed → Solved t.subst sol seed (collect seed t (t.subst sol))

private def Many (sol : Env) (ts : List Ty) :=
  ∀ seed, Agrees sol seed → Solved (substTuple ts) sol seed (collectMany seed ts (substTuple ts sol))

private theorem empty_types : Many sol [] := by
  intro seed ok
  exact ⟨seed,rfl,.refl _,ok,fun _ _ => rfl⟩

private theorem cons_types (h : All sol t) (rest : Many sol ts) : Many sol (t :: ts) := by
  intro seed agree
  obtain ⟨s,head,ext,ok,fix_⟩ := h seed agree
  obtain ⟨bs,tail,more,same,last⟩ := rest s ok
  refine ⟨bs,?_,ext.trans more,same,fun v extra => ?_⟩
  · change (collect seed t (t.subst sol)).bind _ = _
    rw [head]
    exact tail
  change t.subst v :: substTuple ts v = t.subst sol :: substTuple ts sol
  rw [fix_ v (more.trans extra),last v extra]

private theorem all_types (t : Ty) : All sol t := by
  induction t using Ty.rec (motive_2 := Many sol)
  case nil => exact empty_types
  case cons t ts h more => exact cons_types h more
  case var n =>
    intro seed agree
    exact variable_ agree
  case' view writable _ _ => cases writable
  case named h | array h | arrayPrefix h | view.false h | view.true h | cell h | buf h |
      slots h | compact h | ref h | slice h | destinations h | destination h =>
    intro seed agree
    obtain ⟨bs,hit,ext,ok,keep⟩ := h seed agree
    refine ⟨bs,?_,ext,ok,?_⟩
    · simp only [Ty.subst]
      dsimp only [collect, Ty.sliceElement?]
      simpa [substTuple] using hit
    intro more covered
    simp only [Ty.subst]
    congr 1
    exact keep more covered
  all_goals
    intro seed agree
    refine ⟨seed,?_,.refl _,agree,?_⟩
    · simp only [Ty.subst]; rfl
    · intro more _; simp only [Ty.subst]

private theorem all_many (ts : List Ty) : Many sol ts := by
  induction ts with
  | nil => exact empty_types
  | cons t ts ih => exact cons_types (all_types t) ih

theorem complete (works : t.subst sol = a) (agree : Agrees sol seed) :
    Solved t.subst sol seed (collect seed t a) := by
  subst a
  exact all_types t seed agree

theorem complete_many (works : substTuple ts sol = actuals) (agree : Agrees sol seed) :
    Solved (substTuple ts) sol seed (collectMany seed ts actuals) := by
  subst actuals
  exact all_many ts seed agree

theorem receiver_complete (works : t.subst sol = a) : ∃ fixed, Ty.receiverBindings? t a = some fixed := by
  obtain ⟨bs,run,_,_,eq⟩ := complete works (Agrees.empty sol)
  have match_ := (eq bs (.refl _)).trans works
  exact ⟨bs,by simp [Ty.receiverBindings?,run,match_,Except.toOption]⟩

theorem receiver_iff : (Ty.receiverBindings? t a).isSome ↔ ∃ sol, Ty.subst t sol = a := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨_,h⟩ => ⟨_,Ty.receiverBindings?_matches h⟩,fun ⟨_,h⟩ => receiver_complete h⟩

/-- Every compatible solution agrees with every inferred binding. -/
theorem principal (works : Ty.subst t sol = a) (agree : Agrees sol seed)
    (hit : Check.inferCallBinding name seed t a = .ok out) :
    Extends seed out ∧ Agrees sol out ∧ ∀ more, Extends out more → t.subst more = a := by
  obtain ⟨bs,run,ext,ok,eq⟩ := complete works agree
  simp only [Check.inferCallBinding,run,Except.mapError] at hit
  cases Except.ok.inj hit
  exact ⟨ext,ok,fun more h => (eq more h).trans works⟩

private theorem possible (ts actuals : List Ty) :
    ((collectMany [] ts actuals).toOption.any fun bs => substTuple ts bs == actuals) ↔ ∃ bs, substTuple ts bs = actuals := by
  constructor
  · cases collectMany [] ts actuals with
    | error _ => intro h; contradiction
    | ok bs => exact fun h => ⟨bs,eq_of_beq h⟩
  rintro ⟨sol,works⟩
  obtain ⟨bs,run,_,_,eq⟩ := complete_many works (Agrees.empty sol)
  simp [run,Except.toOption,eq bs (.refl _),works]

theorem override_iff : ProcedureBindings.mayOverride methods types ↔
    ∃ pair ∈ methods.targets, ∃ bs, substTuple types bs = pair.1 := by
  rw [ProcedureBindings.mayOverride,List.any_eq_true]
  exact exists_congr fun ⟨ts,target⟩ => and_congr_right fun _ => possible types ts

/-- A receiver target is fixed precisely when the table selects it
    and no simultaneous substitution reaches an exact override. -/
theorem fixed_iff : ProcedureBindings.fixedReceiver? methods types = some name ↔
    methods.receiverTarget? types = some name ∧
      ¬ ∃ pair ∈ methods.targets, ∃ bs, substTuple types bs = pair.1 := by
  rw [←override_iff]
  unfold ProcedureBindings.fixedReceiver?
  cases methods.receiverTarget? types <;> cases ProcedureBindings.mayOverride methods types <;> simp [guard] <;> intro h <;> contradiction

end Vive.Core.TypeBindings
