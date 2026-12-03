-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Range

/-! Connect an authored statement body to its initial symbolic state.
    Arguments of an unsigned domain are checked in declaration order.
    A violated bound refuses before the first statement executes. -/
namespace ViveProofs.Expressions
open Vive.Compiler.Correspondence
open Vive.Core.Reference

/-- Read the argument at its declaration position. Successful name resolution
    and live word arguments make the default for missing names irrelevant. -/
def variables (c : Expression.Source) (args : Slots) : Variables := fun name =>
  match c.fn.params.toList.zipIdx.reverse.find? (·.1.1 == name) with
  | some (_, i) => match args[i]! with
    | some (.word w) => w
    | _ => 0
  | none => 0

def initial (c : Expression.Source) : Expression.State :=
  { vars := Std.HashMap.ofList (c.fn.params.toList.zipIdx.map fun ((n,_),i) => (n,Symbol.value 0 i)) }

def Body (c : Expression.Source) (stmts : List Vive.Surface.Stmt) :=
  ∃ d, c.fn.decl.value = .function d ∧ d.body = .statements stmts.toArray

/-- Each parameter denotes an interval in the unsigned 64-bit range. -/
def WordParameters (c : Expression.Source) :=
  ∀ p ∈ c.fn.params, ∃ d ∈ c.types.domain p.2, Unsigned d

instance : Decidable (WordParameters c) := by unfold WordParameters; infer_instance

private theorem lookup (entries : List ((String × Vive.Surface.Ty) × Nat))
    (m : Std.HashMap String Symbol) (name : String) :
    (m.insertMany (entries.map fun ((n,_),i) => (n,Symbol.value 0 i)))[name]? =
      (((entries.reverse.find? (·.1.1 == name)).map fun x => Symbol.value 0 x.2) <|> m[name]?) := by
  induction entries generalizing m with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,Std.HashMap.insertMany_cons,ih,Std.HashMap.getElem?_insert,
      List.reverse_cons,List.find?_append]
    cases xs.reverse.find? (·.1.1 == name) <;> by_cases h : x.1.1 = name <;> simp [h]

/-- The initial symbolic references agree with the declared argument words. -/
theorem parameterBindings (words : Words c.fn.params.size args) :
    Binds (initial c) #[args] (variables c args) := by
  intro n sym found
  change ((∅ : Std.HashMap String Symbol).insertMany
    (c.fn.params.toList.zipIdx.map fun ((name,_),i) => (name,Symbol.value 0 i)))[n]? = some sym at found
  rw [lookup] at found
  cases h : c.fn.params.toList.zipIdx.reverse.find? (·.1.1 == n) with
  | none => simp [h] at found
  | some pair =>
    simp [h] at found
    subst sym
    obtain ⟨_,i⟩ := pair
    have inside := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
    have bound : i < c.fn.params.size := by simpa using List.snd_lt_of_mem_zipIdx inside
    obtain ⟨w,hword⟩ := words i bound
    simp [Arithmetic.Holds,Symbol.get,variables,h,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hword]

private abbrev Parameter := (String × Vive.Surface.Ty) × Nat

private def accepts (c : Expression.Source) (args : Slots) (p : Parameter) : Bool :=
  match c.types.domain p.1.2,args[p.2]? with
  | some d,some (some (.word x)) => inRange d x
  | _,_ => false

/-- Every argument falls within the mathematical interval of its declared parameter. -/
def validArguments (c : Expression.Source) (args : Slots) : Bool :=
  c.fn.params.zipIdx.toList.all (accepts c args)

private def guards (c : Expression.Source) (p : Parameter) : List Action :=
  match c.types.domain p.1.2 with
  | some d => tests d (.value 0 p.2)
  | none => []

private theorem emit (p : Parameter) :
    (Expression.rangeCheck c.types p.1.2 (.value 0 p.2)).run st =
      .ok ((), {st with actions := st.actions ++ (guards c p).toArray}) := by
  unfold Expression.rangeCheck guards
  cases c.types.domain p.1.2 with
  | none => simp <;> rfl
  | some d =>
    by_cases low : d.lower > 0 <;> by_cases high : d.upper < 2^64-1 <;>
      simp only [tests,low,high,↓reduceIte] <;> rfl

private theorem guards_pure (c : Expression.Source) (p : Parameter) : (guards c p).all Action.pure := by
  unfold guards
  cases c.types.domain p.1.2 with
  | none => simp <;> rfl
  | some d =>
    by_cases low : d.lower > 0 <;> by_cases high : d.upper < 2^64-1 <;>
      simp [tests,low,high,Action.pure]

private theorem preamble (c : Expression.Source) (xs : List Parameter) (st : Expression.State) :
    (forIn xs () fun (p : Parameter) _ => do
      Expression.rangeCheck c.types p.1.2 (.value 0 p.2)
      pure (ForInStep.yield ())).run st =
    .ok ((), {st with actions := st.actions ++ (xs.flatMap (guards c)).toArray}) := by
  induction xs generalizing st with
  | nil => simp <;> rfl
  | cons p ps ih =>
    rw [List.forIn_cons]
    simp only [StateT.run_bind,emit,StateT.run_pure]
    simp only [bind, Except.bind, pure, Except.pure] at ih ⊢
    rw [ih]
    simp [←List.append_toArray,Array.append_assoc]

private theorem bounds (params : WordParameters c) (words : Words c.fn.params.size args)
    (inside : p ∈ c.fn.params.zipIdx.toList) :
    ∃ d w, c.types.domain p.1.2 = some d ∧ Unsigned d ∧ args[p.2]? = some (some (.word w)) := by
  have h := Array.mem_toList.mp inside
  obtain ⟨w,word⟩ := words _ (by simpa using Array.snd_lt_of_mem_zipIdx h)
  obtain ⟨d,hd,safe⟩ := params _ (Array.fst_mem_of_mem_zipIdx h)
  exact ⟨d,w,hd,safe,word⟩

private theorem tests_all (xs : List Parameter)
    (valid : ∀ p ∈ xs, ∃ d w, c.types.domain p.1.2 = some d ∧ Unsigned d ∧ args[p.2]? = some (some (.word w)))
    (prior : ∀ {i w}, args[i]? = some (some (.word w)) → Arithmetic.Holds env (.value 0 i) w) :
    Checks env (xs.flatMap (guards c)) (xs.all (accepts c args)) := by
  induction xs generalizing env with
  | nil => exact Checks.nil env
  | cons p ps ih =>
    obtain ⟨⟨d,w,hd,safe,word⟩,tail⟩ := List.forall_mem_cons.mp valid
    rw [List.flatMap_cons,List.all_cons,guards,accepts,hd,word]
    exact Checks.append (tests_check safe (prior word)) fun ext =>
      ih tail fun h => ext.holds (prior h)

/-- Entry tests either admit the complete tuple of arguments or refuse
    before the first statement can have an effect. -/
def Validates (c : Expression.Source) (args : Slots) (mid : Expression.State) :=
  ∀ {p policy answer rest m ok out final}, Evaluation p policy answer (mid.actions.toList ++ rest) #[args] m ok out final →
    if validArguments c args then ∃ env, env.size = mid.actions.size+1 ∧ Binds mid env (variables c args) ∧
      Evaluation p policy answer rest env m ok out final
    else ok = false ∧ out = none ∧ final = m

/-- The certificate reader constructs its actions by validating the inputs
    and then processing the original statements. -/
theorem extract (accepted : Expression.meaning c = .ok meaning) (body : Body c stmts)
    (params : WordParameters c) (words : Words c.fn.params.size args) :
    ∃ mid sym st, (Expression.statements c stmts).run mid = .ok (sym,st) ∧
      meaning = ⟨st.actions.toList,sym⟩ ∧ mid.actions.toList.all Action.pure = true ∧ Validates c args mid := by
  let xs := c.fn.params.zipIdx.toList
  let actions := xs.flatMap (guards c)
  let mid := {initial c with actions := actions.toArray}
  obtain ⟨d,fn,bdy⟩ := body
  cases d
  cases bdy
  simp only [Expression.meaning,fn,List.toList_toArray,StateT.run_bind] at accepted
  rw [←Array.forIn_toList,preamble] at accepted
  obtain ⟨⟨sym,st⟩,done,eq⟩ := Vive.Core.Result.bind_ok accepted
  refine ⟨mid,sym,st,?_,(Except.ok.inj eq).symm,?_,?_⟩
  · simpa [mid,actions,xs,initial,bind,Except.bind] using done
  · simp only [mid,actions,List.toList_toArray,List.all_eq_true,List.mem_flatMap]
    rintro a ⟨p,_,in_⟩
    exact List.all_eq_true.mp (guards_pure c p) a in_
  · have checks : Checks #[args] actions (validArguments c args) := by
      apply tests_all xs (fun _ h => bounds params words h)
      intro i w h
      simp [Arithmetic.Holds,Symbol.get,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,h]
    intro p policy answer rest m ok out final run
    have result := checks run
    split at result <;> rename_i valid
    · rw [if_pos valid]
      obtain ⟨env,ext,suffix⟩ := result
      exact ⟨env,by simpa [mid,Nat.add_comm] using ext.size,
        fun h => ext.holds (parameterBindings words h),suffix⟩
    · rwa [if_neg valid]

end ViveProofs.Expressions
