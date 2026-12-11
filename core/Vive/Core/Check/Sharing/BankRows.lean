-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.BankEffects
import Vive.Core.Instantiation.ReachProof
import Vive.Core.Typing.Aliases

/-! Successful entries in the bank table have no direct writes
    and include every forwarded place in their callees. -/
namespace Vive.Core.BankEffects

private structure Grows (arity i : Nat) (rows next : Slots) (fact : List Formal → Prop) : Prop where
  size : next.size = arity
  previous : ∀ ys, next[i]? = some (.ok ys) →
    ∃ xs, rows[i]? = some (.ok xs) ∧ xs ⊆ ys ∧ fact ys

private theorem fold {fact : α → List Formal → Prop} {step : Slots → α → Slots}
    (visit : ∀ rows x, rows.size = arity → Grows arity i rows (step rows x) (fact x))
    (monotone : ∀ x xs ys, xs ⊆ ys → fact x xs → fact x ys) (sz : rows.size = arity) :
    Grows arity i rows ((items : List α).foldl step rows) (fun ys => ∀ x ∈ items, fact x ys) := by
  induction items generalizing rows with
  | nil => exact ⟨sz,fun xs h => ⟨xs,h,by simp,by simp⟩⟩
  | cons item rest ih =>
    obtain ⟨size,head⟩ := visit rows item sz
    obtain ⟨size,tail⟩ := ih size
    refine ⟨size,fun ys h => ?_⟩
    obtain ⟨middle,get,sub,later⟩ := tail ys h
    obtain ⟨xs,old,before,first⟩ := head _ get
    exact ⟨xs,old,fun _ hi => sub (before hi),
      List.forall_mem_cons.mpr ⟨monotone _ _ _ sub first,later⟩⟩

private theorem reject (sz : rows.size = arity) (pos : i < arity) :
    Grows arity i rows (rows.set! j (.error msg)) (fun _ => i ≠ j) := by
  rw [Array.set!_eq_setIfInBounds]
  refine ⟨by simp [sz],fun ys h => ?_⟩
  by_cases same : i = j
  · subst j
    simp [sz,pos] at h
  exact ⟨ys,by simpa [Ne.symm same,same] using h,by simp,same⟩

private theorem unwritten (sz : rows.size = arity) (pos : i < arity) :
    Grows arity i rows (localWrite body arity pc rows j) (fun _ => i ≠ j) := by
  unfold localWrite
  split
  · exact reject sz pos
  rename_i absent
  refine ⟨sz,fun ys h => ⟨ys,h,by simp,?_⟩⟩
  rintro rfl
  simp [pos,getElem!_def,h,Except.isOk,Except.toBool] at absent

private theorem forwarded (sz : rows.size = arity) (pos : i < arity) :
    Grows arity i rows (pass arity name rows arg) (fun ys => i = arg.1 → (name,arg.2) ∈ ys) := by
  obtain ⟨j,k⟩ := arg
  unfold pass
  by_cases bound : j < arity <;> simp only [bound,↓reduceIte]
  · refine ⟨by simp [sz],fun ys h => ?_⟩
    rw [Array.getElem?_modify] at h
    by_cases eq : i = j
    · subst j
      cases old : rows[i]? with
      | none => simp [old] at h
      | some v =>
        cases v <;> simp [old,Except.map] at h
        subst ys
        exact ⟨_,rfl,by simp,by simp⟩
    exact ⟨ys,by simpa [Ne.symm eq,eq] using h,by simp,fun h => (eq h).elim⟩
  refine ⟨sz,fun ys h => ⟨ys,h,by simp,fun eq => ?_⟩⟩
  omega


def key (pos : Formal) : Typing.Input := (pos.1.name,pos.2)

def Safe (arity i : Nat) (site : Instr × Nat) (children : List Formal) :=
  i ∉ writes arity site.1 ∧ Typing.forwards i site.1 ⊆ children.map key

private theorem grow_safe (sub : xs ⊆ (ys : List Formal)) (h : Safe arity i site xs) : Safe arity i site ys := by
  refine ⟨h.1,fun x mem => ?_⟩
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp (h.2 mem)
  exact List.mem_map.mpr ⟨v,sub m,rfl⟩

private theorem starts (pos : i < arity) :
    Grows arity i (Array.replicate arity (.ok [])) (initial arity inherited_) (fun _ => ∀ j ∈ inherited_, i ≠ j) := by
  exact fold (fact := fun j _ => i ≠ j) (fun _ _ h => reject h pos) (fun _ _ _ _ h => h) (by simp)

private theorem observes (pos : i < arity) (sz : rows.size = arity) :
    Grows arity i rows (observe body arity rows site) (Safe arity i site) := by
  obtain ⟨ins,pc⟩ := site
  unfold observe
  simp only
  split
  · rename_i name ts args ws y no
    let target : ProcInstance := ⟨name,ts⟩
    have h := fold (items := args.zipIdx) (step := pass arity target)
      (fact := fun arg xs => i = arg.1 → (target,arg.2) ∈ xs)
      (fun _ _ h => forwarded h pos) (fun _ _ _ sub ok eq => sub (ok eq)) sz
    refine ⟨h.size,fun xs get => ?_⟩
    obtain ⟨prev,at_,sub,edges⟩ := h.previous _ get
    refine ⟨prev,at_,sub,by simp [writes],fun k mem => ?_⟩
    obtain ⟨⟨arg,j⟩,atArg,ref⟩ := List.mem_filterMap.mp mem
    by_cases eq : arg = i <;> simp [eq] at ref
    exact List.mem_map.mpr ⟨(target,j),edges _ atArg eq.symm,ref⟩
  have h := fold (items := writes arity ins) (step := localWrite body arity pc)
    (fact := fun j _ => i ≠ j) (fun _ _ size => unwritten size pos) (fun _ _ _ _ hx => hx) sz
  refine ⟨h.size,fun xs get => ?_⟩
  obtain ⟨prev,at_,sub,clear_⟩ := h.previous _ get
  refine ⟨prev,at_,sub,fun bad => clear_ i bad rfl,?_⟩
  unfold Typing.forwards
  split <;> simp_all

theorem read_row (scan : uses q = .ok rows) (bound : i < q.decl.args.length) (row : rows[i]! = .ok children) :
    i ∉ inherited q ∧ ∃ sites, q.reachable = .ok sites ∧ ∀ s ∈ sites, Safe q.decl.args.length i s children := by
  unfold uses at scan
  split at scan
  · cases scan
    simp [getElem!_def,bound] at row
  simp only [pure_bind,CheckedProc.foldReachable_eq] at scan
  obtain ⟨sites,ran,scan⟩ := Result.bind_ok scan
  have first := starts (inherited_ := inherited q) bound
  have all := fold (items := sites) (step := observe q.decl.body q.decl.args.length)
    (fact := Safe q.decl.args.length i) (fun _ _ size => observes bound size) (fun _ _ _ => grow_safe) first.size
  rw [Except.ok.inj scan] at all
  have valid : i < rows.size := by rwa [all.size]
  have present : rows[i]? = some (.ok children) := by simp [getElem!_def,valid,←row]
  obtain ⟨_,initial_,_,safe⟩ := all.previous _ present
  obtain ⟨_,_,_,untouched⟩ := first.previous _ initial_
  exact ⟨fun bad => untouched _ bad rfl,sites,ran,safe⟩

end Vive.Core.BankEffects

