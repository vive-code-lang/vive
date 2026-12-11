-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Flow
import Vive.Analysis.DifferenceSound
import Vive.Core.Difference.Certificate
import Vive.ControlFlow.ReachProof

/-! Algebra of certified gap rows and their interpretation under a
    fixed frame valuation. Reference execution uses the same lookup
    and edge rules with a changing frame. -/
namespace Vive.Core.GapPlan
open Analysis.Difference (Action Facts Valid Values transfer_sound covered_valid bound_sound rename_sound)

private theorem stable_name (t : EdgeTransfer) (h : t.stable x = true) :
    t.rename x = some x := by
  cases x with
  | zero | extent => rfl
  | result => contradiction
  | word i | version i _ =>
    simp only [EdgeTransfer.stable, Bool.and_eq_true, Bool.not_eq_true, beq_iff_eq] at h
    have same : key t.before i = key t.after i := by simp [key, Names.stamp?, h.1.2, h.2]
    simp [EdgeTransfer.rename, EdgeTransfer.renameWord, h.1.1, same] <;> split <;> simp_all

private theorem filterMap_self {xs : List α} {test : α → Bool} {f : α → Option α}
    (all : xs.all test = true) (keeps : ∀ x, test x = true → f x = some x) : xs.filterMap f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at all
    simp [keeps x all.1, ih all.2]

/-- Reusing the row gives exactly the result of parallel renaming. -/
theorem EdgeTransfer.apply_eq (t : EdgeTransfer) (f : Facts) :
    t.apply f = (t.effect.apply f).rename t.rename := by
  unfold EdgeTransfer.apply
  dsimp only
  split
  · rename_i same
    rcases Bool.and_eq_true_iff.mp same with ⟨gs,ds⟩
    symm
    unfold Facts.rename
    congr 1
    · apply filterMap_self gs
      intro g h
      rcases Bool.and_eq_true_iff.mp h with ⟨a,b⟩
      simp [stable_name t a, stable_name t b]
    · apply filterMap_self ds
      intro d h
      rcases (Bool.and_eq_true_iff.mp h).imp_left Bool.and_eq_true_iff.mp with ⟨⟨r,a⟩,b⟩
      simp [stable_name t r, stable_name t a, stable_name t b]
  · rfl

theorem Slice.exit_mem (b : Slice) (op : Op) (yes no : Nat) (ok : Bool) :
    let dst := if ok then yes else no
    (dst,b.transfer pc dst op ok) ∈ b.exits pc op yes no := by
  cases ok <;> simp only [Bool.false_eq_true,if_false,if_true,Slice.exits]
  all_goals split
  all_goals first | simp | skip
  rename_i merged
  obtain ⟨⟨same,e⟩,w⟩ := (Bool.and_eq_true_iff.mp merged).imp_left Bool.and_eq_true_iff.mp
  subst_vars
  have eq := beq_iff_eq.mp same
  subst no
  simp_all [Slice.transfer,EdgeTransfer.mk.injEq]

private theorem of_any {o : Option α} (h : o.any f = true) : ∃ x, o = some x ∧ f x = true := by
  cases o <;> simp_all

/-- A proved gap constrains every valuation satisfying the certificate at
    that site. Reference visits and abstract models share this lookup. -/
theorem Plan.certifiedBound (plan : Plan p) (hit : plan.proveGap pc high low width = true) :
    ∃ c : Certificate p, c.basis.tracks low ∧ c.basis.tracks high ∧
      ∀ {f : Facts} {v : Values}, v .zero = 0 → Analysis.factAt c.states.expand pc = some f →
        Valid v f → v (atNames (c.basis.atPC pc) low) + width ≤ v (atNames (c.basis.atPC pc) high) := by
  obtain ⟨c,conditions⟩ := plan.witness hit
  obtain ⟨n,found,fit⟩ := of_any conditions
  unfold Certificate.width? at found
  split at found <;> try contradiction
  rename_i tracked
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp tracked
  obtain ⟨facts,hf,hn⟩ := Option.bind_eq_some.mp found
  refine ⟨c,lo,hi,?_⟩
  intro f v zero atPC valid
  rw [c.states.lookup atPC] at hf; cases hf
  have bound := bound_sound zero valid hn
  have := of_decide_eq_true fit
  omega

@[simp] private theorem Model.value_key (m : Model) : m.value (key n i) = m.word i := by
  cases h : n.stamp? i <;> simp [key,h,Model.value]

private theorem Model.premises (m : Model) (n s : Names) (ok : Bool) (op : Op) :
    (operation n ok op).Permits m.value m.value = (operation s ok op).Permits m.value m.value := by
  unfold operation
  split <;> simp [Action.Permits]
  cases ok <;> simp

private theorem Model.renamed (m : Model) (t : EdgeTransfer) (x y : Analysis.Difference.Value)
    (h : t.rename x = some y) : m.value y = m.value x := by
  have changeWord (i : Nat) (x : Analysis.Difference.Value) (same : m.value x = m.word i)
      (hit : t.renameWord i x = some y) : m.value y = m.value x := by
    let src := if t.wrote i then Analysis.Difference.Value.result i else key t.before i
    change (if x == src then some (key t.after i) else
      if x == key t.after i || x == .result i then none else some x) = some y at hit
    split at hit
    · rw [←Option.some.inj hit, m.value_key, same]
    · split at hit <;> try contradiction
      rw [Option.some.inj hit]
  cases x with
  | zero | extent => cases h; rfl
  | word i | result i | version i _ => exact changeWord i _ rfl h

private theorem Model.visit (m : Model) (reached : (m.reached p)[pc]? = some true) :
    Analysis.Visit (fun src (_ : Unit) dst (_ : Unit) => dst ∈ m.successors p src) () pc () := by
  unfold Model.reached at reached
  cases ran : ControlFlow.reachable p.code.size (m.successors p) with
  | error _ => simp [ran,Except.toOption] at reached
  | ok bits =>
    have path := ((ControlFlow.reachable_exact ran).marked pc).mp (by simpa [ran] using reached)
    clear reached
    induction path with
    | root top => simp at top; subst_vars; exact .entry
    | step _ edge mem ih => cases Except.ok.inj edge; exact .next ih mem

private theorem Model.transfer (m : Model) (b : Slice)
    (mem : dst ∈ m.successors p pc) :
    ∃ t, (dst,t) ∈ ((b.project p)[pc]?.getD []) ∧ t.effect.action.Permits m.value m.value := by
  unfold Model.successors at mem
  split at mem
  · rename_i target hit
    simp only [List.mem_singleton] at mem
    subst dst
    refine ⟨b.jump pc target, ?_, True.intro⟩
    simp [Slice.project,Array.getElem?_mapIdx,hit]
  · rename_i op yes no hit
    obtain ⟨side,_,allowed⟩ := List.mem_filterMap.mp mem
    split at allowed <;> try contradiction
    rename_i permits
    cases allowed
    refine ⟨b.transfer pc (if side then yes else no) op side,?_,?_⟩
    · simp only [Slice.project,Array.getElem?_mapIdx,hit,Option.map_some,Option.getD_some]
      exact b.exit_mem op yes no side
    · simp only [Slice.transfer]
      split
      · rwa [m.premises _ ⟨0,{}⟩]
      · exact True.intro
  · contradiction

private theorem Model.edge (m : Model) (b : Slice) (valid : Valid m.value f)
    (mem : dst ∈ m.successors p pc) :
    ∃ out, (dst,out) ∈ propagate (b.project p) pc f ∧ Valid m.value out := by
  obtain ⟨t,found,act⟩ := m.transfer b mem
  refine ⟨t.apply f,List.mem_map.mpr ⟨_,found,rfl⟩,?_⟩
  rw [EdgeTransfer.apply_eq]
  exact rename_sound (transfer_sound rfl rfl valid (fun _ _ => rfl) act) (m.renamed t)

/-- A certified gap holds in every fixed valuation that reaches the site. -/
theorem Plan.gap_in_model (plan : Plan p) (m : Model) (reached : (m.reached p)[pc]? = some true)
    (hit : plan.proveGap pc high low width = true) :
    m.value low + width ≤ m.value high := by
  obtain ⟨cert,_,_,bound⟩ := plan.certifiedBound hit
  obtain ⟨f,atPC,valid⟩ := Analysis.closedBy_facts_at_visit
    (meaning := fun _ f _ => Valid m.value f) cert.closed (by constructor <;> simp)
    (fun eq v => covered_valid rfl v eq)
    (fun h e => m.edge cert.basis h e) (m.visit reached)
  have fit := bound rfl atPC valid
  have names (v : Analysis.Difference.Value) :
      m.value (atNames (cert.basis.atPC pc) v) = m.value v := by
    cases v <;> first | rfl | exact m.value_key
  rwa [names,names] at fit

private theorem Model.keeps (m : Model) {plan : Plan p} {uses : Array Demand} {u : Demand}
    (member : u ∈ uses) (width : u.width ≤ k) (hit : plan.proveGap u.pc u.high u.low k) :
    u ∈ m.remaining p uses := by
  unfold remaining
  dsimp only
  split
  · exact member
  · apply Array.mem_filter.mpr
    refine ⟨member,?_⟩
    by_cases reached : (m.reached p)[u.pc]? = some true
    · have := plan.gap_in_model m reached hit
      simp [reached]; omega
    · simp [reached]

/-- A refutation also covers wider requests for the same pair at the same site. -/
theorem Model.rulesOut_width (skip : Model.rulesOut p models uses) (member : u ∈ uses)
    (width : u.width ≤ k) (plan : Plan p) :
    plan.proveGap u.pc u.high u.low k = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have kept : u ∈ models.foldl (fun pending m => m.remaining p pending) uses :=
    Analysis.Difference.fold_preserves (P := fun pending : Array Demand => u ∈ pending)
      models member (fun m _ _ found => m.keeps found width hit)
  simp [Model.rulesOut,Array.isEmpty_iff] at skip
  simp [skip] at kept

end Vive.Core.GapPlan
