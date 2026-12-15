-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Scalar.Decision
import Vive.Core.Check.Sharing.ReadPlan
import Vive.Core.Instantiation

/-! A successful language-level read-only decision justifies a
    preservation obligation at every relevant input position.
    A linked provider must grant the read at that position. -/
namespace ViveProofs.Inputs.Scalar
open Vive.Core

def Promise (d : Proc) (i : Nat) :=
  match d.nativeLeaf with
  | some (.linked w) => i ∈ w.readOnly
  | _ => Foreign.retainedInput d i = true

def Accepts (q : CheckedProc) (i : Nat) (active : Available) :=
  if q.decl.nativeLeaf.isSome then Promise q.decl i else Body q i active

def Obligations (g : Checked) (active : Available) :=
  ∀ e, active e → ∃ q, g.findProc? e.1 = some q ∧ Accepts q e.2 active

def Assured (g : Checked) (r : ScalarInputs.Formal) := ∃ active, active r ∧ Obligations g active

private theorem direct_permits {i ins} (safe : ScalarInputs.keeps i ins) : Kind.word.permits d a i ins := by
  unfold Kind.permits
  split
  · rename_i n ts args w yes no
    intro j m
    have h := List.mem_of_getElem? m
    simp [ScalarInputs.keeps,ScalarInputs.untouched,h] at safe
  · exact ScalarInputs.direct_keeps safe
  · trivial

theorem Check.accepts (h : Check true q i active) : Accepts q i active := by
  unfold Check provider? at h
  unfold Accepts Promise
  cases e : q.decl.nativeLeaf
  · simpa [e] using h
  rename_i w
  cases w <;> simp only [e,Option.isSome_some,if_true] at h ⊢
  all_goals first | exact h | simpa [ScalarInputs.eligible,e] using h.1

theorem Obligations.body (h : Obligations g active) (member : active (n,i)) (found : g.findProc? n = some q) :
    Accepts q i active := by
  obtain ⟨_,hit,a⟩ := h _ member
  cases Option.some.inj (hit.symm.trans found)
  exact a

/-- Each linked input reached by the proof has its own published read grant. -/
theorem Obligations.linked (h : Obligations g active) (member : active (n,i))
    (found : g.findProc? n = some q) (leaf : q.decl.nativeLeaf = some (.linked w)) :
    i ∈ w.readOnly := by
  simpa [Accepts,Promise,leaf] using h.body member found

private theorem one (found : g.findProc? n = some q) (test : Accepts q i (· = (n,i))) : Assured g (n,i) :=
  ⟨(· = (n,i)),rfl,fun _ a => a.symm ▸ ⟨q,found,test⟩⟩

theorem recursive (h : checked g true k) : Assured g k := by
  obtain ⟨head,all⟩ := checked_iff.mp h
  refine ⟨(· ∈ ScalarInputs.forwardingPlan g k),head,fun j active => ?_⟩
  obtain ⟨q,proc,ok⟩ := all j active
  exact ⟨q,proc,ok.accepts⟩

theorem obligations (ok : ScalarInputs.acceptsReadOnly g q i) (lookup : g.findProc? n = some q) : Assured g (n,i) := by
  have key : q.decl.name = n := by
    rw [Checked.findProc?_eq] at lookup
    exact eq_of_beq (List.find?_some (p := fun v : CheckedProc => v.decl.name == n) lookup)
  rw [examined,Decision] at ok
  split at ok
  · rename_i w e
    apply one lookup
    simpa [Accepts,Promise,e] using ok
  · rename_i w other e
    apply one lookup
    cases w <;> simp_all [Accepts,Promise]
  · rename_i e
    rw [key] at ok
    rcases ok with d|r
    · apply one lookup
      rw [Accepts,e]
      exact ⟨d.2.1,fun _ m => direct_permits (d.2.2 _ m)⟩
    · exact recursive r

/-- Reusing a scalar permission at an unreachable call is justified by
    the worker's general preservation obligations. -/
theorem readCheck (reader : ScalarInputs.Reader p)
    (found : p.findProc? n = some q)
    (reuse : (reader.readVisits prior known unreachable).check n i ≠ .always) :
    Assured p (n,i) := by
  apply obligations _ found
  rw [← indexed]
  change ((p.indexByName _)[n]?).elim ScalarInputs.ReadCheck.never _ ≠ .always at reuse
  rw [Checked.indexByName_eq,found] at reuse
  dsimp only [Option.map,Option.elim,Prod.casesOn] at reuse
  split at reuse
  · rename_i test
    have grant := (Bool.and_eq_true_iff.mp test).2
    let permission := fun j => ScalarInputs.acceptsReadOnly p q j (.indexed p)
    have uncached (query : {k // k = permission}) (ok : query.val i) : permission i := by
      rwa [query.property] at ok
    dsimp only [deferredIndex,Thunk.get,ScalarInputs.Reader.withInputs] at grant
    exact uncached _ grant
  · exact (reuse rfl).elim

open StorageInputs in
/-- Skipping a plain owner's specialization excludes exclusive access and
    direct writes in the selected worker. Opaque workers need a header grant. -/
theorem ownerCheck {p : Checked} (reader : ScalarInputs.Reader p)
    (found : p.findProc? n = some q) (slot : q.decl.args[i]? = some s)
    (reuse : (reader.readVisits prior known unreachable).needsBody n ty i = false) :
    ty.owns = true ∧ (Arenas.ofChecked p).contains ty = false ∧ exclusive q.decl s = false ∧
    (if q.decl.isMethod || q.decl.nativeLeaf.isSome then headerRead q.decl s i = true else
      ∀ ins ∈ q.code, i ∉ writes (loans p q.decl) ins) := by
  have m : Position p (n,i) := ⟨q,found,(List.getElem?_eq_some_iff.mp slot).1⟩
  have first (follow) : (n,i) ∈ (ScalarInputs.Frontier.closure reader.context.val follow (n,i)).1 := by
    rw [reader.context.property]
    exact m.first _
  simp only [ScalarInputs.Reader.readVisits,Bool.or_eq_false_iff,Bool.not_eq_false'] at reuse
  obtain ⟨⟨owned,plain⟩,all⟩ := reuse
  have permit : StorageInputs.permits (StorageInputs.checked p (.forLoans p)) (n,i) :=
    List.all_eq_true.mp all _ (first _)
  simp only [StorageInputs.permits,StorageInputs.checked,Checked.indexByName_eq,found] at permit
  have grant : (checkedSlots p q (.forLoans p))[i]? = some true := beq_iff_eq.mp permit
  simp only [checkedSlots,Array.getElem?_mapIdx,List.getElem?_toArray,slot] at grant
  refine ⟨owned,plain,?_⟩
  split at grant <;> rename_i h
  · simpa [h] using grant
  · simp only [h,if_false]
    simpa [changes,Std.HashSet.contains_ofList,List.mem_flatMap] using grant

end ViveProofs.Inputs.Scalar
