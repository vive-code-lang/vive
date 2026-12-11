-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Dependents.Closure
import Vive.Core.CallEffects

/-! Soundness and termination of the call restriction analysis. -/
namespace Vive.Core

/-- For the actual checked bodies, admission is preserved by every callee. -/
def CallRestrictions.Closed (r : CallRestrictions) (policy : CallPolicy)
    (procedures : List CheckedProc) : Prop :=
  ∀ q ∈ procedures, q.decl.name ∉ r.blocked →
    q.violation? policy r.nativeTypes = .ok none ∧
    ∃ sites, q.callSites = .ok sites ∧ ∀ c ∈ sites, c.1 ∉ r.blocked

private def Allowed (r : CallRestrictions) (direct : List String) (edges : List (String × String)) :=
  ∀ n, n ∉ r.blocked → n ∉ direct ∧ ∀ m, (n,m) ∈ edges → m ∉ r.blocked

theorem CallPolicy.collectBodies_cons (policy : CallPolicy) (native : Std.HashSet String) :
    policy.collectBodies native (q :: qs) direct edges = (do
      let reason ← q.violation? policy native
      let calls ← q.callSites
      policy.collectBodies native qs (if reason.isSome then q.decl.name :: direct else direct)
        (calls.map (fun c => (q.decl.name,c.1)) ++ edges)) := by
  rw [collectBodies,collect]
  simp only [bind_assoc,pure_bind]

private theorem collect_closed {r : CallRestrictions} {qs : List CheckedProc}
    (built : CallPolicy.collectBodies policy r.nativeTypes qs seeds edges = .ok (direct,graph))
    (accepted : Allowed r direct graph) : Allowed r seeds edges ∧ r.Closed policy qs := by
  induction qs generalizing seeds edges with
  | nil =>
    cases Except.ok.inj built
    exact ⟨accepted,by simp [CallRestrictions.Closed]⟩
  | cons q rest ih =>
    rw [CallPolicy.collectBodies_cons] at built
    obtain ⟨reason, localCheck, next⟩ := Result.bind_ok built
    obtain ⟨sites, callCheck, next⟩ := Result.bind_ok next
    obtain ⟨previous, facts⟩ := ih next
    constructor
    · intro n ok
      obtain ⟨a,b⟩ := previous n ok
      refine ⟨fun bad => a ?_,fun m edge => b m (List.mem_append.mpr (.inr edge))⟩
      split <;> simp [bad]
    · intro d here ok
      rcases List.mem_cons.mp here with first|later
      · subst d
        obtain ⟨a,b⟩ := previous _ ok
        cases reason with
        | some why => simp at a
        | none =>
          refine ⟨localCheck,sites,callCheck,fun c member => b c.1 ?_⟩
          exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨c,member,rfl⟩))
      · exact facts _ later ok

/-- The name exclusion graph starts with all method bindings and then
    incorporates local violations and each body's feasible call sites. -/
theorem Checked.restrictions_graph {p : Checked} (issued : p.callRestrictions insts policy = .ok r) :
    let methods := CallPolicy.Methods.collect p.methods
    r.blocked = .ofList r.names ∧ CallPolicy.native policy p = .ok r.nativeTypes ∧ ∃ seeds edges,
      CallPolicy.collectBodies policy r.nativeTypes p.procs [] methods.2 = .ok (seeds,edges) ∧
      dependents edges (methods.1 ++ seeds) = .ok r.names ∧
      CallPolicy.decisions p insts seeds = .ok r.instances ∧ r.selected = .ofList r.instances ∧
      CallPolicy.openEffects p seeds edges r.blocked = .ok r.openEffects := by
  unfold Checked.callRestrictions CallPolicy.sources CallPolicy.propagate at issued
  simp only [bind_assoc,pure_bind,CallPolicy.Sources.names] at issued
  obtain ⟨_,native,issued⟩ := Result.bind_ok issued
  obtain ⟨⟨seeds,edges⟩,collected,issued⟩ := Result.bind_ok issued
  obtain ⟨_,walk,issued⟩ := Result.bind_ok issued
  obtain ⟨_,decisions,issued⟩ := Result.bind_ok issued
  obtain ⟨_,effects,issued⟩ := Result.bind_ok issued
  cases Except.ok.inj issued
  exact ⟨rfl,native,seeds,edges,collected,walk,decisions,rfl,effects⟩

def CallRestrictions.Bound (r : CallRestrictions) (methods : MethodTable) : Prop :=
  ∀ n, n ∉ r.blocked → ¬ CallPolicy.Methods.Missing methods n ∧
    ∀ k, CallPolicy.Methods.Dispatch methods n k → k ∉ r.blocked

theorem Checked.restrictions_linked {p : Checked} (issued : p.callRestrictions insts policy = .ok r) :
    r.Closed policy p.procs ∧ r.Bound p.methods := by
  obtain ⟨names,_,seeds,graph,run,closure,_⟩ := Checked.restrictions_graph issued
  have member : ∀ a, a ∈ r.blocked ↔ a ∈ r.names := by
    intro a
    rw [names,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,List.contains_iff_mem]
  have allowed : Allowed r seeds graph := by
    intro n outside
    have ok := unaffected_calls closure (mt (member n).mpr outside)
    exact ⟨fun h => ok.1 (List.mem_append_right _ h),fun b e => mt (member b).mp (ok.2 b e)⟩
  obtain ⟨edges,checked⟩ := collect_closed run allowed
  refine ⟨checked,?_⟩
  intro n outside
  have ok := (unaffected_calls closure (mt (member n).mpr outside)).1
  exact ⟨fun h => ok (List.mem_append_left _ ((CallPolicy.Methods.missing_iff _).mpr h)),
    fun k h => (edges n outside).2 k ((CallPolicy.Methods.dispatch_iff _).mpr h)⟩

theorem Checked.restrictions_closed {p : Checked} (issued : p.callRestrictions insts policy = .ok r) :
    r.blocked = .ofList r.names ∧ r.Closed policy p.procs :=
  ⟨(Checked.restrictions_graph issued).1,(Checked.restrictions_linked issued).1⟩

theorem Checked.callPolicy_closed {p : Checked} (_resolved : p.methods = [])
    (issued : p.callRestrictions [] policy = .ok r) : r.Closed policy p.procs :=
  (Checked.restrictions_closed issued).2

private theorem bind_total {xs : Result α} {f : α → Result β} (run : ∃ x, xs = .ok x)
    (next : ∀ x, ∃ y, f x = .ok y) : ∃ z, (xs >>= f) = .ok z := by
  obtain ⟨x,rfl⟩ := run
  exact next x

theorem CallPolicy.Storage.total (rs : List Record) : ∃ ys, resolve rs = .ok ys := by
  unfold resolve
  dsimp only
  split
  · exact ⟨_,rfl⟩
  · simp only [List.forIn_pure_yield_eq_foldl,pure_bind]
    apply bind_total (dependents_total _ _)
    exact fun _ => ⟨_,rfl⟩

theorem CheckedProc.violation_ok (q : CheckedProc) (sites : q.callSites.isOk) :
    ∃ v, q.violation? policy native = .ok v := by
  unfold CheckedProc.callSites at sites
  cases flow : q.bodyFlow
  · rw [flow] at sites; cases sites
  · unfold CheckedProc.violation?
    simp only [CheckedProc.filterMapReachable,flow,bind,Except.bind,pure,Except.pure]
    repeat' first | exact ⟨_,rfl⟩ | split

private theorem bodies_ok (qs : List CheckedProc) :
    (∃ out, CallPolicy.collectBodies policy native qs direct edges = .ok out) ↔ ∀ q ∈ qs, q.callSites.isOk := by
  induction qs generalizing direct edges with
  | nil => simp [CallPolicy.collectBodies,CallPolicy.collect]
  | cons q rest ih =>
    rw [List.forall_mem_cons]
    constructor
    · rintro ⟨_,hit⟩
      rw [CallPolicy.collectBodies_cons] at hit
      obtain ⟨_,_,more⟩ := Result.bind_ok hit
      obtain ⟨_,sites,more⟩ := Result.bind_ok more
      exact ⟨by rw [sites]; rfl,ih.mp ⟨_,more⟩⟩
    · rintro ⟨yes,all⟩
      obtain ⟨v,ok⟩ := CheckedProc.violation_ok (policy := policy) (native := native) q yes
      cases e : q.callSites
      · rw [e] at yes; cases yes
      rw [CallPolicy.collectBodies_cons,ok,e]
      exact ih.mpr all

private theorem openEffects_total (p : Checked) (direct edges blocked) :
    ∃ effects, CallPolicy.openEffects p direct edges blocked = .ok effects := by
  unfold CallPolicy.openEffects
  dsimp only
  split
  · exact ⟨_,rfl⟩
  split
  · exact ⟨_,rfl⟩
  apply bind_total (dependents_total _ _)
  intro intrinsic
  exact bind_total (dependents_total _ _) (fun _ => ⟨_,rfl⟩)

/-- When inspecting all checked bodies for a policy, restriction
    analysis succeeds exactly when the reachability pass succeeds on each body. -/
theorem Checked.callRestrictions_iff (p : Checked) (policy : CallPolicy) :
    (∃ r, p.callRestrictions [] policy = .ok r) ↔ ∀ q ∈ p.procs, q.callSites.isOk := by
  constructor
  · rintro ⟨_,ran⟩
    obtain ⟨_,_,_,_,collected,_⟩ := Checked.restrictions_graph ran
    exact (bodies_ok _).mp ⟨_,collected⟩
  intro all
  unfold Checked.callRestrictions CallPolicy.sources CallPolicy.propagate
  simp only [bind_assoc,pure_bind,CallPolicy.Sources.names]
  apply bind_total
  · unfold CallPolicy.native
    split
    · exact ⟨_,rfl⟩
    · exact CallPolicy.Storage.total _
  intro native
  apply bind_total ((bodies_ok _).mpr all)
  rintro ⟨direct,edges⟩
  apply bind_total (dependents_total _ _)
  intro names
  apply bind_total ⟨[],rfl⟩
  intro decisions
  apply bind_total _ (fun _ => ⟨_,rfl⟩)
  exact openEffects_total _ _ _ _

/-- Name-only queries preserve the result and diagnostics of the full
    policy analysis. Building the open generic profile cannot fail. -/
theorem Checked.excludedProcs_eq (p : Checked) (policy : CallPolicy) :
    p.excludedProcs policy = (do return (← p.callRestrictions [] policy).names) := by
  unfold Checked.excludedProcs Checked.callRestrictions
  cases policy.sources p
  · rfl
  rename_i s
  obtain ⟨names,hit⟩ := dependents_total s.edges (s.missing ++ s.direct)
  obtain ⟨effects,issued⟩ := openEffects_total p s.direct s.edges (.ofList names)
  simp [CallPolicy.propagate,CallPolicy.Sources.names,CallPolicy.decisions,hit,issued,bind,Except.bind,pure,Except.pure]

theorem Checked.faultingProcs_eq (p : Checked) :
    p.faultingProcs = (do return (← p.callRestrictions [] .noFault).names) :=
  p.excludedProcs_eq .noFault

end Vive.Core
