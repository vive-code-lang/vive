-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StorageInputs
import Vive.Core.Typing.FieldSubstitution
import ViveProofs.Packages.Storage

/-! Follow representation edges after substituting the fields of each applied layout. -/
namespace ViveProofs.Packages.Storage
open Vive.Core Vive.Analysis.Reachable

/-- Each stored nominal has a well-formed, fully applied layout. -/
def TypedLayouts (rs : List Record) (root : Ty) :=
  ∀ n args r, Stored rs [root] (.named n args) → (Record.byName rs)[n]? = some r →
    Typing.FieldsTyped rs r ∧ args.length = r.params.length

private theorem children_subst (typed : TypedLayouts rs root) (seen : Stored rs [root] t)
    (concrete : ∀ n, t ≠ .var n) (bs : List (String × Ty)) :
    children rs (t.subst bs) = (children rs t).map (List.map (·.subst bs)) := by
  cases t <;> simp only [Ty.subst,children,pure,Except.pure,Except.map,List.map] <;> try rfl
  case var n => exact (concrete n rfl).elim
  case named n args =>
    cases h : (Record.byName rs)[n]? with
    | none => rfl
    | some r =>
      obtain ⟨ok,size⟩ := typed n args r seen h
      simp [ok.fields_subst args size bs,Function.comp_def]

private theorem Stored.instantiate (typed : TypedLayouts rs root) (seen : Stored rs [root] t) (bs) :
    Stored rs [root.subst bs] (t.subst bs) := by
  induction seen with
  | root hit => exact .root (List.mem_singleton.mpr (by rw [List.mem_singleton.mp hit]))
  | @step p ts c before called member ih =>
    have concrete : ∀ n, p ≠ .var n := by
      rintro n rfl
      simp only [children, pure, Except.pure, Except.ok.injEq] at called
      subst ts
      contradiction
    have next := children_subst typed before concrete bs
    rw [called] at next
    exact .step ih next (List.mem_map.mpr ⟨c, member, rfl⟩)

private theorem Stored.trans (before : Stored rs [root] t) (seen : Stored rs [t] u) :
    Stored rs [root] u := by
  induction seen with
  | root hit => rwa [List.mem_singleton.mp hit]
  | step _ called member ih => exact .step ih called member

/-- Substitution adds storage only at variables reached through actual
    representation edges. Phantom arguments have no such edge. -/
theorem stored_subst (typed : TypedLayouts rs root) (bs) :
    Stored rs [root.subst bs] u ↔
      (∃ t, Stored rs [root] t ∧ t.subst bs = u) ∨
      (∃ n, Stored rs [root] (.var n) ∧ Stored rs [(Ty.var n).subst bs] u) := by
  constructor
  · intro seen
    induction seen with
    | root hit => exact .inl ⟨root, .root (by simp), (List.mem_singleton.mp hit).symm⟩
    | @step p ts c before called member ih =>
      rcases ih with ⟨t,known,rfl⟩ | ⟨n,known,path⟩
      · by_cases isVar : ∃ n, t = .var n
        · obtain ⟨n,rfl⟩ := isVar
          exact .inr ⟨n,known,.step (.root (by simp)) called member⟩
        rw [children_subst typed known (by simpa using isVar) bs] at called
        cases steps : children rs t with
        | error _ => simp [steps,Except.map] at called
        | ok ys =>
          rw [steps] at called
          have eq : ys.map (·.subst bs) = ts := Except.ok.inj called
          subst ts
          obtain ⟨v,hv,eq⟩ := List.mem_map.mp member
          exact .inl ⟨v,.step known steps hv,eq⟩
      · exact .inr ⟨n,known,.step path called member⟩
  · rintro (⟨t,known,rfl⟩ | ⟨n,known,path⟩)
    · exact Stored.instantiate typed known bs
    · exact (Stored.instantiate typed known bs).trans path

def ArenaFree (rs : List Record) (t : Ty) := ∀ e, ¬Stored rs [t] (.destinations e)

theorem free_subst (typed : TypedLayouts rs root) (bs) :
    ArenaFree rs (root.subst bs) ↔ ArenaFree rs root ∧
      ∀ n, Stored rs [root] (.var n) → ArenaFree rs ((Ty.var n).subst bs) := by
  constructor
  · intro free
    constructor
    · intro e seen
      exact free (e.subst bs) (by simpa [Ty.subst] using Stored.instantiate typed seen bs)
    · intro n seen e path
      exact free e ((Stored.instantiate typed seen bs).trans path)
  · rintro ⟨direct,args⟩ e hit
    rcases (stored_subst typed bs).mp hit with ⟨t,seen,eq⟩ | ⟨n,seen,hit⟩
    · cases t <;> simp only [Ty.subst,reduceCtorEq] at eq
      case destinations t => exact direct t seen
      case var n =>
        apply args n seen e
        exact .root (List.mem_singleton.mpr (by simpa [Ty.subst] using eq.symm))
    · exact args n seen e hit

theorem noDestinations_iff (run : Ty.storedTypes (Record.byName rs) [root] = .ok stored) :
    stored.any (· matches .destinations _) = false ↔ ArenaFree rs root := by
  constructor
  · intro none t seen
    have hit : stored.any (· matches .destinations _) = true :=
      List.any_eq_true.mpr ⟨.destinations t,(stored_iff run).mpr seen,rfl⟩
    simp [none] at hit
  · intro free
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨ty,seen,yes⟩ := List.any_eq_true.mp found
    cases ty <;> simp at yes
    exact free _ ((stored_iff run).mp seen)

private def arena (t : Ty) := t matches .destinations _
private def named (t : Ty) := t matches .named ..

private theorem childFree (free : ArenaFree rs t) (edge : children rs t = .ok [u]) : ArenaFree rs u := by
  intro e hit
  have child : Stored rs [t] u := .step (.root (by simp)) edge (by simp)
  exact free e (child.trans hit)

private theorem explicitFree (t : Ty) (simple : t.anyTerm named = false) (free : ArenaFree rs t) :
    t.anyTerm arena = false := by
  induction t using Ty.rec (motive_2 := fun _ => True)
  all_goals try trivial
  all_goals simp [Ty.anyTerm,Ty.inner?,named,arena] at simple ⊢
  case destinations e ih => exact free e (.root (by simp))
  all_goals
    rename_i ih
    exact ih simple (childFree free rfl)

private def storedArena (rs : List Record) (t : Ty) :=
  (Ty.storedTypes (Record.byName rs) [t]).toOption.any (·.any arena)

private theorem storedFree (free : ArenaFree rs t) : storedArena rs t = false := by
  unfold storedArena
  cases h : Ty.storedTypes (Record.byName rs) [t] with
  | ok stored => exact (noDestinations_iff h).mpr free
  | error _ => rfl

theorem checkedFree {p : Checked} (free : ArenaFree p.records t) : (StorageInputs.Arenas.ofChecked p).contains t = false := by
  change (if t.anyTerm named then (t.anyTerm arena || _) && storedArena p.records t else t.anyTerm arena) = false
  split
  · simp [storedFree free]
  · rename_i simple
    exact explicitFree t (by simpa using simple) free

private theorem forLoans (p : Checked) (t : Ty) : (StorageInputs.Arenas.forLoans p).stored t = storedArena p.records t := by
  let targets := p.procs.flatMap fun q => q.decl.slots.filterMap (·.ty.inner?)
  exact congrFun (TypeQuery.memo targets id (fun ty => ty.anyTerm named) (storedArena p.records)).property t

theorem declaredFree {p : Checked} (free : ArenaFree p.records t) : (StorageInputs.Arenas.forLoans p).contains t = false := by
  change (if t.anyTerm named then (t.anyTerm arena || _) && (StorageInputs.Arenas.forLoans p).stored t
    else t.anyTerm arena) = false
  rw [forLoans]
  exact checkedFree free

end ViveProofs.Packages.Storage
