-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Dispatch
import Vive.Core.SourceScope.Visibility
import Vive.Core.Result.Lists

/-! Parallel dispatch rewrites a body or introduces a worker whose
    parameters and arguments come from a lexically resolved native leaf. -/
namespace Vive.Core.Check
open Result

/-- The provider pass retargets calls in a caller and forwards
    their two outcomes in each new worker. -/
inductive Retargeted : Line → Prop where
  | call (row : Line) (called : row.words = "call" :: target :: rest) : Retargeted (retargetWorker name row)

def ProviderRows (d : Proc) (rows : Array Line) := ∀ l ∈ rows, l ∈ d.body ∨ Retargeted l
def ProviderAdapter (d : Proc) := ∃ name target callee caller line, d = providerWorker name target callee caller line

theorem ProviderAdapter.commands (h : ProviderAdapter d) : d.body.toList.all fun l => ["call","return"].contains (l.words.headD "") := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  rfl

private theorem ProviderRows.refl : ProviderRows d d.body := fun _ h => .inl h

private theorem ProviderRows.update (old : ProviderRows d rows) (next : Retargeted l) :
    ProviderRows d (rows.set! i l) := by
  intro current member
  obtain ⟨j,at_⟩ := Array.mem_iff_getElem?.mp member
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds] at at_
  split at at_
  · split at at_ <;> try contradiction
    cases Option.some.inj at_
    exact .inr next
  exact old _ (Array.mem_of_getElem? at_)

inductive ProviderOrigin (d q : Proc) : Prop
  | body (shape : q = {d with body := q.body}) (rows : ProviderRows d q.body)
  | forward (native : d.nativeLeaf.isSome) (params : q.params = d.params)
      (args : q.args = d.args) (locals : q.locals = []) (kind : q.floatFamily = false)
      (name : q.name.toList.head? = some '(') (callback : q.callback = none) (rows : ProviderAdapter q)
      (aliases : q.valueInputs = [] ∧ q.stagedResults = [])
      (leaf : q.nativeLeaf = none) (ordinary : q.isMethod = false) (mode : q.foreignMode = .localCall)

private def Originates (src : List Proc) (q : Proc) := ∃ d ∈ src, ProviderOrigin d q
private def Sourced (src ds : List Proc) := ∀ q ∈ ds, Originates src q

private theorem pushed (old : Sourced src (xs : Array Proc).toList) (d : Originates src q) :
    Sourced src (xs.push q).toList := by
  rw [Array.push_toList]
  exact List.forall_mem_append.mpr ⟨old, by simpa using d⟩

private abbrev Names := Std.HashMap (String × String) String
private def Workers (src : List Proc) (d : Proc) (s : MProd (Array Line) (MProd Names (Array Proc))) :=
  ProviderRows d s.1 ∧ Sourced src s.2.2.toList
private def Joined (src : List Proc) (s : MProd Names (MProd (Array Proc) (Array Proc))) :=
  Sourced src s.2.1.toList ∧ Sourced src s.2.2.toList

theorem parallel_origin (done : parallelProviders p [] = .ok q) :
    ∀ r ∈ q.procs, ∃ d ∈ p.procs, ProviderOrigin d r := by
  change Sourced p.procs q.procs
  have input : Sourced p.procs p.procs := fun d m => ⟨d,m,.body rfl ProviderRows.refl⟩
  simp only [parallelProviders, pure_bind] at done
  split at done <;> try {cases done; exact input}
  split at done <;> try {cases done; exact input}
  obtain ⟨scope, base, done⟩ := bind_ok done
  obtain ⟨extended, empty, done⟩ := bind_ok done
  have := Except.ok.inj (show Except.ok scope = .ok extended from empty)
  subst extended
  have selected (origin n) (callee : Proc) (found : (scope.resolve origin n).toOption = some callee) :
      ∃ d ∈ p.procs, callee = {d with name := callee.name} := by
    cases hit : scope.resolve origin n <;> simp [hit, Except.toOption] at found
    cases found
    have info := ProcedureScope.bind_lexical base
    have mem := info.resolves hit
    rw [info.ordered] at mem
    obtain ⟨d, member, rfl⟩ := List.mem_map.mp mem
    exact ⟨d, member, ProcedureScope.installed_shape base member⟩
  obtain ⟨⟨names, old, extra⟩, loop, done⟩ := bind_ok done
  cases done
  rw [Array.toList_append]
  unfold Sourced
  rw [List.forall_mem_append]
  apply forIn_inv loop (Joined p.procs) (by simp [Joined, Sourced])
  intro d member state out inv step
  have original {body} (rows : ProviderRows d body) : Originates p.procs {d with body} := ⟨d, member, .body rfl rows⟩
  split at step
  · cases step
    exact ⟨pushed inv.1 (original ProviderRows.refl), inv.2⟩
  obtain ⟨⟨lines,cache,batch⟩, body, step⟩ := bind_ok step
  cases step
  have updated : Workers p.procs d ⟨lines,cache,batch⟩ := by
    rw [Std.Range.forIn_eq_forIn_range'] at body
    apply forIn_inv body (Workers p.procs d) ⟨ProviderRows.refl,inv.2⟩
    intro pc _ state out inv step
    split at step <;> try {cases step; exact inv}
    split at step <;> try {cases step; exact inv}
    split at step <;> try {cases step; exact inv}
    obtain ⟨⟨_,_,batch⟩, body, step⟩ := bind_ok step
    cases step
    apply forIn_inv body (Workers p.procs d) inv
    intro n _ state out inv step
    split at step <;> try {cases step; exact inv}
    split at step <;> try {cases step; exact inv}
    rename_i callee found
    split at step <;> try {cases step; exact inv}
    rename_i native
    have replace_ (name) : Retargeted (retargetWorker name d.body[n]!) := .call _ (by assumption)
    obtain ⟨d, member, shape⟩ := selected _ _ _ found
    split at step
    · cases step; exact ⟨inv.1.update (replace_ _),inv.2⟩
    cases step
    refine ⟨inv.1.update (replace_ _),pushed inv.2 ?_⟩
    refine ⟨d,member,.forward ?_ ?_ ?_ rfl rfl ?_ rfl ⟨_,_,_,_,_,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl⟩
    · rw [shape] at native; exact native
    · have eq := congrArg Proc.params shape; exact eq
    · have eq := congrArg Proc.args shape; exact eq
    · change (Identifier.fresh _ '_' _).toList.head? = _
      rw [(Identifier.fresh_extends ..).choose_spec]
      rfl
  exact ⟨pushed inv.1 (original updated.1),updated.2⟩

end Vive.Core.Check
