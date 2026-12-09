-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Structural
import Vive.Core.Disposal.ResourcePath

/-! A resource in a specialized type either was already in its owned structure
or came through an owned parameter of the source type. Relating the fields on
both sides lets this proof follow the actual record substitutions. -/

namespace Vive.Core.Disposal

mutual
/-- Relate a type to a specialization. An unchanged field variable belongs
    to its declaring scope; a substituted variable belongs to the caller. -/
private inductive Inst (env : List (String × Ty)) : Ty → Ty → Prop where
  | same : Inst env t t
  | param : env.lookup n = some value → Inst env (.var n) value
  | named : InstArgs env xs ys → Inst env (.named n xs) (.named n ys)
  | array : Inst env a b → Inst env (.array n a) (.array n b)
  | arrayPrefix : Inst env a b → Inst env (.arrayPrefix n a) (.arrayPrefix n b)
  | view : Inst env a b → Inst env (.view w a) (.view w b)
  | buffer : Inst env a b → Inst env (.buf a) (.buf b)
  | slots : Inst env a b → Inst env (.slots a) (.slots b)
  | compact : Inst env a b → Inst env (.compact a) (.compact b)
  | destinations : Inst env a b → Inst env (.destinations a) (.destinations b)
  | destination : Inst env a b → Inst env (.destination a) (.destination b)
  | cell : Inst env a b → Inst env (.cell a) (.cell b)
  | ref : Inst env a b → Inst env (.ref a) (.ref b)
  | slice : Inst env a b → Inst env (.slice a) (.slice b)
private inductive InstArgs (env : List (String × Ty)) : List Ty → List Ty → Prop where
  | nil : InstArgs env [] []
  | cons : Inst env x y → InstArgs env xs ys → InstArgs env (x :: xs) (y :: ys)
end

private theorem InstArgs.lookup (args : InstArgs env xs ys) (params : List String) (n : String) :
    Inst env ((Ty.var n).subst (params.zip xs)) ((Ty.var n).subst (params.zip ys)) := by
  induction xs generalizing ys params with
  | nil => cases args; simp [Ty.subst, List.zip]; exact .same
  | cons x xs ih =>
    cases args with
    | cons rel rest =>
      cases params with
      | nil => simp [Ty.subst,List.zip]; exact .same
      | cons k ks =>
        by_cases eq : n = k
        · subst n; simpa [Ty.subst,List.zip,List.lookup] using rel
        · have miss : (n == k) = false := beq_eq_false_iff_ne.mpr eq
          simpa [Ty.subst,List.zip,List.lookup,miss] using ih rest ks

private theorem Inst.subst (left right : List (String × Ty))
    (vars : ∀ n, Inst env ((Ty.var n).subst left) ((Ty.var n).subst right)) (t : Ty) :
    Inst env (t.subst left) (t.subst right) := by
  induction t using Ty.rec (motive_2 := fun xs =>
    InstArgs env (xs.map (·.subst left)) (xs.map (·.subst right)))
  case var => exact vars _
  case named _ _ ih => simpa only [Ty.subst] using Inst.named ih
  case array _ _ ih => simpa only [Ty.subst] using Inst.array ih
  case arrayPrefix _ _ ih => simpa only [Ty.subst] using Inst.arrayPrefix ih
  case view _ _ ih => simpa only [Ty.subst] using Inst.view ih
  case buf _ ih => simpa only [Ty.subst] using Inst.buffer ih
  case slots _ ih => simpa only [Ty.subst] using Inst.slots ih
  case compact _ ih => simpa only [Ty.subst] using Inst.compact ih
  case destinations _ ih => simpa only [Ty.subst] using Inst.destinations ih
  case destination _ ih => simpa only [Ty.subst] using Inst.destination ih
  case cell _ ih => simpa only [Ty.subst] using Inst.cell ih
  case ref _ ih => simpa only [Ty.subst] using Inst.ref ih
  case slice _ ih => simpa only [Ty.subst] using Inst.slice ih
  case nil => exact .nil
  case cons _ _ h t => exact .cons h t
  all_goals simp only [Ty.subst]; exact .same

theorem subst_empty (t : Ty) : t.subst [] = t := by
  induction t using Ty.rec (motive_2 := fun xs => xs.map (·.subst []) = xs)
  all_goals simp_all [Ty.subst,List.lookup]

private theorem Inst.actual (env : List (String × Ty)) (t : Ty) : Inst env t (t.subst env) := by
  have varCase (n : String) : Inst env ((Ty.var n).subst []) ((Ty.var n).subst env) := by
    cases found : env.lookup n with
    | none => simp [Ty.subst,found]; exact .same
    | some v => simpa [Ty.subst,found] using Inst.param found
  simpa only [subst_empty] using Inst.subst [] env varCase t

private theorem InstArgs.fieldMember (args : InstArgs env xs ys) {r : Record} {g : Field}
    (member : g ∈ r.fieldsAt ys) : ∃ f ∈ r.fieldsAt xs, Inst env f.ty g.ty := by
  obtain ⟨field,decl,rfl⟩ := List.mem_map.mp member
  refine ⟨{field with ty := field.ty.subst (r.params.zip xs)},List.mem_map.mpr ⟨field,decl,rfl⟩,?_⟩
  exact Inst.subst _ _ (args.lookup r.params) field.ty

private def Origin (env : List (String × Ty)) (records : List Record) (t : Ty) : Prop :=
  OwnsResource records t ∨
    ∃ n value, OwnsParam records n t ∧ env.lookup n = some value ∧ OwnsResource records value

private theorem Origin.step (edge : OwnedEdge records parent child)
    (childOrigin : Origin env records child) : Origin env records parent := by
  rcases childOrigin with present | ⟨n,v,openPath,bound,owns⟩
  · exact .inl (.next edge present)
  · exact .inr ⟨n,v,.next edge openPath,bound,owns⟩

private theorem Inst.origin (owned : OwnsResource records result) :
    ∀ {t}, Inst env t result → Origin env records t := by
  induction owned with
  | here found mandatory =>
    intro t rel
    cases rel with
    | same => exact .inl (.here found mandatory)
    | param bind => exact .inr ⟨_,_,.here,bind,.here found mandatory⟩
    | named => exact .inl (.here found mandatory)
  | next edge owns ih =>
    intro t rel
    cases rel with
    | same => exact .inl (.next edge owns)
    | param bind => exact .inr ⟨_,_,.here,bind,.next edge owns⟩
    | array rest => cases edge; exact Origin.step .array (ih rest)
    | arrayPrefix rest => cases edge; exact Origin.step .arrayPrefix (ih rest)
    | view rest => cases edge
    | buffer rest => cases edge; exact Origin.step .buffer (ih rest)
    | slots rest => cases edge; exact Origin.step .slots (ih rest)
    | compact rest => cases edge; exact Origin.step .compact (ih rest)
    | destinations rest => cases edge
    | destination rest => cases edge
    | cell rest => cases edge; exact Origin.step .cell (ih rest)
    | ref rest => cases edge
    | slice rest => cases edge
    | named args =>
      cases edge with
      | field found ordinary visible member =>
        obtain ⟨field,member',child⟩ := args.fieldMember member
        exact Origin.step (.field found ordinary visible member') (ih child)

/-- Every resource in a specialized type was present in its owned structure
    or entered through an actually owned parameter. -/
theorem subst_resource_origin (owned : OwnsResource records (t.subst env)) :
    OwnsResource records t ∨
      ∃ n value, OwnsParam records n t ∧ env.lookup n = some value ∧ OwnsResource records value :=
  Inst.origin owned (Inst.actual env t)

/-- A checked implicit disposer remains free of owned resources after
    substitution if each populated dependency has that property. An unused
    or phantom argument imposes no condition on the specialization. -/
theorem specialized_disposer_excludes_resource {t : Ty} {env : List (String × Ty)}
    (admitted : t.dropParams records = some deps)
    (ground : ∀ n ∈ deps, ∀ v, env.lookup n = some v → ¬ OwnsResource records v) :
    ¬ OwnsResource records (t.subst env) := by
  intro owned
  rcases subst_resource_origin owned with already | ⟨n,v,path,found,resource⟩
  · exact admitted_has_no_owned_resource ⟨deps,admitted⟩ already
  · exact ground n (owned_parameter_in_summary path admitted) v found resource

private theorem bound_name {params : List String} {args : List Ty}
    (bound : (params.zip args).lookup n = some v) : n ∈ params := by
  induction params generalizing args with
  | nil => simp [List.zip,List.lookup] at bound
  | cons p ps ih =>
    cases args with
    | nil => simp [List.zip,List.lookup] at bound
    | cons arg rest =>
      by_cases eq : n = p
      · exact List.mem_cons.mpr (.inl eq)
      · have miss : (n == p) = false := beq_eq_false_iff_ne.mpr eq
        exact List.mem_cons_of_mem _ (ih (by simpa [List.zip,List.lookup,miss] using bound))

private theorem grounded_row {p : Checked} {proc : CheckedProc} {t : Ty} {outer : List Ty}
    {known : Rows}
    (contributes : ∃ row, (proc.decl.name,row) ∈ known ∧
      ∃ deps, t.dropParams p.records = some deps ∧ ∀ n ∈ deps, n ∈ proc.decl.params → n ∈ row) :
    ∃ row, (proc.decl.name,row) ∈ known ∧
      ((∀ n ∈ row, ∀ v, (proc.decl.params.zip outer).lookup n = some v → ¬ OwnsResource p.records v) →
        ¬ OwnsResource p.records (t.subst (proc.decl.params.zip outer))) := by
  obtain ⟨row,found,deps,admitted,contained⟩ := contributes
  refine ⟨row,found,?_⟩
  intro safe
  apply specialized_disposer_excludes_resource admitted
  intro n wanted v bound
  exact safe n (contained n wanted (bound_name bound)) v bound

/-- Grounding the inferred row also protects each selected local disposition. -/
theorem checked_local_specialization {p : Checked} {proc : CheckedProc} {sites : List Analysis.Site}
    {chosen : Analysis.Site} {faulty : CallRestrictions} {t : Ty}
    (inferred : Analysis.Solution p faulty known) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (wanted : t ∈ Analysis.localTypes proc chosen) (outer : List Ty) :
    ∃ row, (proc.decl.name,row) ∈ known ∧
      ((∀ n ∈ row, ∀ v, (proc.decl.params.zip outer).lookup n = some v → ¬ OwnsResource p.records v) →
        ¬ OwnsResource p.records (t.subst (proc.decl.params.zip outer))) :=
  grounded_row (checked_local_argument inferred declared body selected wanted)

/-- Grounding a caller's inferred row protects the actual type forwarded to a
    required callee parameter. These are the bindings used by instantiation. -/
theorem checked_call_specialization {p : Checked} {proc : CheckedProc} {sites : List Analysis.Site}
    {chosen : Analysis.Site} {faulty : CallRestrictions} {name formal : String} {t : Ty}
    (inferred : Analysis.Solution p faulty known) (declared : proc ∈ p.procs)
    (body : proc.filterMapReachable (Analysis.select p faulty) = .ok sites) (selected : chosen ∈ sites)
    (call : Analysis.instruction chosen = .step (.call name args actuals windows) yes no)
    (resolved : Analysis.bindings chosen = some binds) (bound : (formal,t) ∈ binds)
    (required : formal ∈ (known.lookup name).getD []) (outer : List Ty) :
    ∃ row, (proc.decl.name,row) ∈ known ∧
      ((∀ n ∈ row, ∀ v, (proc.decl.params.zip outer).lookup n = some v → ¬ OwnsResource p.records v) →
        ¬ OwnsResource p.records (t.subst (proc.decl.params.zip outer))) :=
  grounded_row (checked_call_argument inferred declared body selected call resolved bound required)

end Vive.Core.Disposal
