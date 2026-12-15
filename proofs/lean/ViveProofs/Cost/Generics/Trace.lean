-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeBindingsProof

/-! VC-019. Read the structure of the actual type argument alongside
    its pattern, left to right. An inspection counts the cells read
    to test nominal arity, and a variable asks for binding evidence.
    Folding the requests stops on the production collector's first
    conflict. The event sequence is independent of the initial bindings. -/
namespace ViveProofs.Cost.Generics

open Vive.Core TypeBindings

inductive Event
  | inspect (arityCells : Nat)
  | parameter (name : String) (value : Ty)

mutual
  def trace : Ty → Ty → List Event
    | .var n, t => [.parameter n t]
    | .named f xs, .named a ys =>
      if f != a then [.inspect 0] else
        .inspect (xs.length + ys.length) :: (if xs.length == ys.length then traces xs ys else [])
    | .view u f, .view v a => .inspect 0 :: (if !u || v then trace f a else [])
    | .view false f, .bytes | .view _ f, .mutbytes => .inspect 0 :: trace f .octet
    | .array m f, .array n a | .arrayPrefix m f, .arrayPrefix n a => .inspect 0 :: (if m == n then trace f a else [])
    | .view _ f, a@(.named ..) | .view false f, .ref a@(.named ..)
    | .view true f, .buf a | .view true f, .array _ a
    | .destinations f, .destinations a | .destination f, .destination a
    | .cell f, .cell a | .buf f, .buf a | .slots f, .slots a | .compact f, .compact a
    | .ref f, .ref a => .inspect 0 :: trace f a
    | .slice f, parent | .view false f, parent => match parent.sliceElement? with
      | some a => .inspect 0 :: trace f a
      | none => [.inspect 0]
    | _, _ => [.inspect 0]

  def traces : List Ty → List Ty → List Event
    | p :: ps, t :: ts => trace p t ++ traces ps ts
    | _, _ => []
end

def step (seed : Env) : Event → Except Conflict Env
  | .inspect _ => .ok seed
  | .parameter n t => bindParameter seed n t

def read (seed : Env) (events : List Event) := events.foldlM step seed

@[simp] theorem read_nil (seed : Env) : read seed [] = .ok seed := rfl

theorem read_cons (seed : Env) (event rest) :
    read seed (event :: rest) = (step seed event).bind (fun bs => read bs rest) := by
  simp only [read,List.foldlM_cons]; rfl

@[simp] theorem read_check : read seed (.inspect n :: rest) = read seed rest := by rw [read_cons]; rfl

@[simp] theorem read_single : read seed [.parameter n t] = bindParameter seed n t := by
  rw [read_cons]
  simp only [step,read_nil]
  cases bindParameter seed n t <;> rfl

theorem read_append (xs ys : List Event) :
    read seed (xs ++ ys) = (read seed xs).bind (fun bs => read bs ys) := by
  unfold read; rw [List.foldlM_append]; rfl

private theorem traces_cons
    (head : ∀ t seed, read seed (trace p t) = collect seed p t)
    (tail : ∀ ts seed, read seed (traces ps ts) = collectMany seed ps ts) :
    read seed (traces (p :: ps) ts) = collectMany seed (p :: ps) ts := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    change read seed (trace p t ++ traces ps ts) = (do collectMany (← collect seed p t) ps ts)
    simp only [read_append, head, tail, bind, Except.bind]

theorem trace_eq (p t : Ty) (seed : Env) : read seed (trace p t) = collect seed p t := by
  induction p using Ty.rec (motive_2 := fun ps => ∀ ts seed,
    read seed (traces ps ts) = collectMany seed ps ts) generalizing t seed
  case nil => rfl
  case cons hp hs ts seed => exact traces_cons hp hs
  case var => exact read_single
  case' view w _ _ => cases w
  all_goals cases t
  -- A shared view can borrow through a reference to a record or sequence.
  case' view.false.ref elem => cases elem
  all_goals first
    | rfl
    | dsimp only [trace, collect, gather]
      simp_all [pure, Except.pure, bind, Except.bind, collect, collectMany]
      all_goals repeat' (split <;> simp_all)

theorem traces_eq (ps ts : List Ty) (seed : Env) : read seed (traces ps ts) = collectMany seed ps ts := by
  induction ps generalizing ts seed with
  | nil => rfl
  | cons p ps ih => exact traces_cons (trace_eq p) ih

private theorem step_eq (ok : step seed e = .ok next) :
    next.lookup n = some t ↔ seed.lookup n = some t ∨ Event.parameter n t = e := by
  cases e with
  | inspect _ => cases Except.ok.inj ok; simp
  | parameter name value =>
    cases get : seed.lookup name with
    | none =>
      simp only [step,bindParameter,get,pure,Except.pure] at ok
      cases Except.ok.inj ok
      by_cases eq : n = name
      · subst n; simp [get,eq_comm]
      · simp [eq,List.lookup_cons,beq_eq_false_iff_ne.mpr eq]
    | some old =>
      by_cases eq : old = value
      · subst old
        simp [step,bindParameter,get,pure,Except.pure,bind,Except.bind] at ok
        subst next
        refine ⟨Or.inl,fun h => ?_⟩
        rcases h with h | h
        · exact h
        · cases h; exact get
      · simp [step,bindParameter,get,eq,throw,bind,Except.bind] at ok

/-- Every resulting entry comes from the seed or from a specific
    parameter occurrence, and every such entry is retained. -/
theorem read_lookup (hit : read seed req = .ok out) :
    out.lookup n = some t ↔ seed.lookup n = some t ∨ Event.parameter n t ∈ req := by
  induction req generalizing seed with
  | nil => cases Except.ok.inj hit; simp
  | cons x xs ih =>
    rw [read_cons] at hit
    cases h : step seed x <;> rw [h] at hit
    · contradiction
    rw [ih hit,step_eq h,List.mem_cons,or_assoc]

theorem collected (hit : collect seed p a = .ok out) :
    out.lookup n = some t ↔ seed.lookup n = some t ∨ Event.parameter n t ∈ trace p a :=
  read_lookup ((trace_eq _ _ _).trans hit)

def Covers (seed : Env) (es : List Event) (out : Env) :=
  Extends seed out ∧ ∀ n t, Event.parameter n t ∈ es → out.lookup n = some t

theorem read_covers (hit : read seed es = .ok out) : Covers seed es out :=
  ⟨fun _ _ h => (read_lookup hit).mpr (.inl h),fun _ _ h => (read_lookup hit).mpr (.inr h)⟩

theorem least (hit : read seed es = .ok out) (witness : Covers seed es env) : Extends out env := by
  intro n t h
  rcases (read_lookup hit).mp h with old | used
  · exact witness.1 _ _ old
  · exact witness.2 _ _ used

private theorem available (old : Extends seed env) (event : ∀ n t, Event.parameter n t = x → env.lookup n = some t) :
    ∃ bs, step seed x = .ok bs := by
  cases x with
  | inspect _ => exact ⟨seed,rfl⟩
  | parameter n t =>
    cases get : seed.lookup n with
    | none => exact ⟨(n,t)::seed,by simp [step,bindParameter,get,pure,Except.pure]⟩
    | some u =>
      cases Option.some.inj ((old n u get).symm.trans (event n t rfl))
      exact ⟨seed,by simp [step,bindParameter,get,pure,Except.pure,bind,Except.bind]⟩

theorem Covers.read (h : Covers seed es env) : ∃ out, read seed es = .ok out := by
  induction es generalizing seed with
  | nil => exact ⟨seed,rfl⟩
  | cons x xs ih =>
    have known n t (hit : Event.parameter n t = x) := h.2 n t (List.mem_cons.mpr (.inl hit))
    obtain ⟨bs,ran⟩ := available h.1 known
    have keep : Extends bs env := by
      intro n t hit
      rcases (step_eq ran).mp hit with earlier | now
      · exact h.1 _ _ earlier
      · exact known _ _ now
    obtain ⟨out,ok⟩ := ih ⟨keep,fun _ _ h' => h.2 _ _ (List.mem_cons_of_mem _ h')⟩
    rw [read_cons,ran]
    exact ⟨out,ok⟩

theorem collect_iff : (∃ out, collect seed p t = .ok out) ↔ ∃ sol, Covers seed (trace p t) sol := by
  rw [←trace_eq]
  exact ⟨fun ⟨out,h⟩ => ⟨out,read_covers h⟩,fun ⟨_,h⟩ => h.read⟩

private theorem mismatch : step seed e = .error (n,a,b) ↔ e = .parameter n b ∧ seed.lookup n = some a ∧ a ≠ b := by
  constructor
  · intro hit
    cases e with
    | inspect _ => contradiction
    | parameter m v =>
      cases eq : seed.lookup m <;> simp only [step,bindParameter,eq] at hit
      · contradiction
      rename_i old
      by_cases same : old = v
      · simp [same,pure,Except.pure,bind,Except.bind] at hit
      · simp only [beq_eq_false_iff_ne.mpr same,Bool.not_false,↓reduceIte] at hit
        cases Except.error.inj hit
        exact ⟨rfl,eq,same⟩
  · rintro ⟨rfl,eq,ne⟩
    simp [step,bindParameter,eq,ne,bind,Except.bind,throw]

def ConflictAt (seed : Env) (es : List Event) (name : String) (previous current : Ty) :=
  ∃ seen rest env, es = seen ++ Event.parameter name current :: rest ∧
    read seed seen = .ok env ∧ env.lookup name = some previous ∧ previous ≠ current

/-- The source of the conflict is precisely the first request whose
    value disagrees with a previously determined binding. -/
theorem first_conflict : read seed es = .error (n,a,b) ↔ ConflictAt seed es n a b := by
  constructor
  · intro hit
    induction es generalizing seed with
    | nil => contradiction
    | cons e es ih =>
      rw [read_cons] at hit
      cases run : step seed e <;> rw [run] at hit
      · cases Except.error.inj hit
        obtain ⟨rfl,found,ne⟩ := mismatch.mp run
        exact ⟨[],es,seed,rfl,rfl,found,ne⟩
      · obtain ⟨used,rest,env,eq,ok,get,ne⟩ := ih hit
        exact ⟨e::used,rest,env,by rw [eq,List.cons_append],by rw [read_cons,run]; exact ok,get,ne⟩
  · rintro ⟨used,rest,env,rfl,ok,get,ne⟩
    rw [read_append,ok]
    change read env _ = _
    rw [read_cons,mismatch.mpr ⟨rfl,get,ne⟩]
    rfl

def diagnostic (worker n : String) (a b : Ty) :=
  s!"'{n}' in '{worker}' matches both '{a.spelling}' and '{b.spelling}'. Use the same type for every occurrence of '{n}'."

theorem error_iff : Check.inferCallBinding worker seed p t = .error msg ↔
    ∃ n a b, ConflictAt seed (trace p t) n a b ∧ msg = diagnostic worker n a b := by
  unfold Check.inferCallBinding
  rw [←trace_eq]
  constructor
  · intro hit
    cases run : read seed (trace p t) <;> rw [run] at hit
    · rename_i triple
      rcases triple with ⟨n,a,b⟩
      exact ⟨n,a,b,first_conflict.mp run,(Except.error.inj hit).symm⟩
    · contradiction
  · rintro ⟨n,a,b,found,rfl⟩
    rw [first_conflict.mpr found]
    rfl

end ViveProofs.Cost.Generics
