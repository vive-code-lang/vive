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

/-- A body rewrite keeps the complete declaration and its program-counter
    space. An adapter introduced by the pass is a private local worker. -/
inductive WorkerOrigin (src : List Proc) (q : Proc) : Prop
  | rewrite (d : Proc) (member : d ∈ src) (shape : q = {d with body := q.body}) (size : q.body.size = d.body.size)
  | adapter (leaf : q.nativeLeaf = none) (hidden : q.isPrivate = true)

private def Originates (src deps : List Proc) (q : Proc) := (∃ d ∈ src ++ deps, ProviderOrigin d q) ∧ WorkerOrigin src q
private def Sourced (src deps ds : List Proc) := ∀ q ∈ ds, Originates src deps q

private theorem pushed (old : Sourced src deps (xs : Array Proc).toList) (d : Originates src deps q) :
    Sourced src deps (xs.push q).toList := by
  rw [Array.push_toList]
  exact List.forall_mem_append.mpr ⟨old, by simpa using d⟩

private abbrev Names := Std.HashMap (String × String) String
private def Workers (src deps : List Proc) (d : Proc) (s : MProd (Array Line) (MProd Names (Array Proc))) :=
  ProviderRows d s.1 ∧ s.1.size = d.body.size ∧ Sourced src deps s.2.2.toList
private def Joined (src deps : List Proc) (s : MProd Names (MProd (Array Proc) (Array Proc))) :=
  Sourced src deps s.2.1.toList ∧ Sourced src deps s.2.2.toList

theorem parallel_origins (done : parallelProviders p headers = .ok q) :
    ∀ r ∈ q.procs, (∃ d ∈ p.procs ++ headers, ProviderOrigin d r) ∧ WorkerOrigin p.procs r := by
  change Sourced p.procs headers q.procs
  have original (d : Proc) (member : d ∈ p.procs) {body} (rows : ProviderRows d body) (same : body.size = d.body.size) :
      Originates p.procs headers {d with body} := ⟨⟨d,List.mem_append_left _ member,.body rfl rows⟩,.rewrite d member rfl same⟩
  have input : Sourced p.procs headers p.procs := fun d mem => original d mem ProviderRows.refl rfl
  simp only [parallelProviders, pure_bind] at done
  split at done <;> try {cases done; exact input}
  split at done <;> try {cases done; exact input}
  obtain ⟨_,base,done⟩ := bind_ok done
  obtain ⟨scope,extended,done⟩ := bind_ok done
  have selected (origin n) (callee : Proc) (found : (scope.resolve origin n).toOption = some callee) :
      ∃ d ∈ p.procs ++ headers, callee = {d with name := callee.name} := by
    cases hit : scope.resolve origin n <;> simp [hit, Except.toOption] at found
    cases found
    cases (ProcedureScope.resolve_iff base extended).mp hit with
    | here local_ => exact ⟨_,List.mem_append_left _ local_.1,ProcedureScope.installed_shape base local_.1⟩
    | exported _ public_ => exact ⟨_,public_.1,rfl⟩
  obtain ⟨⟨names, old, extra⟩, loop, done⟩ := bind_ok done
  cases done
  rw [Array.toList_append]
  unfold Sourced
  rw [List.forall_mem_append]
  apply forIn_inv loop (Joined p.procs headers) (by simp [Joined, Sourced])
  intro d member state out inv step
  split at step
  · cases step
    exact ⟨pushed inv.1 (original d member ProviderRows.refl rfl), inv.2⟩
  obtain ⟨⟨lines,cache,batch⟩, body, step⟩ := bind_ok step
  cases step
  have updated : Workers p.procs headers d ⟨lines,cache,batch⟩ := by
    rw [Std.Range.forIn_eq_forIn_range'] at body
    apply forIn_inv body (Workers p.procs headers d) ⟨ProviderRows.refl,rfl,inv.2⟩
    intro pc _ state out inv step
    split at step <;> try {cases step; exact inv}
    split at step <;> try {cases step; exact inv}
    split at step <;> try {cases step; exact inv}
    obtain ⟨⟨_,_,batch⟩, body, step⟩ := bind_ok step
    cases step
    apply forIn_inv body (Workers p.procs headers d) inv
    intro n _ state out inv step
    split at step <;> try {cases step; exact inv}
    split at step <;> try {cases step; exact inv}
    rename_i callee found
    split at step <;> try {cases step; exact inv}
    rename_i native
    have replace_ (name) : Retargeted (retargetWorker name d.body[n]!) := .call _ (by assumption)
    obtain ⟨d, member, shape⟩ := selected _ _ _ found
    have size (l) : (state.1.set! n l).size = state.1.size := by simp [Array.set!_eq_setIfInBounds]
    split at step
    · cases step; exact ⟨inv.1.update (replace_ _),(size _).trans inv.2.1,inv.2.2⟩
    cases step
    refine ⟨inv.1.update (replace_ _),(size _).trans inv.2.1,pushed inv.2.2 ?_⟩
    refine ⟨?_,.adapter rfl rfl⟩
    refine ⟨d,member,.forward ?_ ?_ ?_ rfl rfl ?_ rfl ⟨_,_,_,_,_,rfl⟩ ⟨rfl,rfl⟩ rfl rfl rfl⟩
    · rw [shape] at native; exact native
    · have eq := congrArg Proc.params shape; exact eq
    · have eq := congrArg Proc.args shape; exact eq
    · change (Identifier.fresh _ '_' _).toList.head? = _
      rw [(Identifier.fresh_extends ..).choose_spec]
      rfl
  exact ⟨pushed inv.1 (original d member updated.1 updated.2.1),updated.2.2⟩

theorem parallel_origin (done : parallelProviders p [] = .ok q) :
    ∀ r ∈ q.procs, ∃ d ∈ p.procs, ProviderOrigin d r := by
  intro r mem
  simpa only [List.append_nil] using (parallel_origins done r mem).1

end Vive.Core.Check
