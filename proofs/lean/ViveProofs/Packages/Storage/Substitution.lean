-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StorageInputs
import Vive.Core.Typing.FieldSubstitution
import ViveProofs.Packages.Records.Bounds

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

private theorem contains_eq (p : Checked) (t : Ty) :
    (StorageInputs.Arenas.forLoans p).contains t = (StorageInputs.Arenas.ofChecked p).contains t := by
  unfold StorageInputs.Arenas.contains
  rw [forLoans]
  rfl

theorem declaredFree {p : Checked} (free : ArenaFree p.records t) : (StorageInputs.Arenas.forLoans p).contains t = false := by
  rw [contains_eq]
  exact checkedFree free

private theorem substitute (t : Ty) {bs : List (String × Ty)}
    (actual : ∀ n u, bs.lookup n = some u → u.anyTerm arena = false) :
    t.anyTerm arena = false → (t.subst bs).anyTerm arena = false := by
  induction t using Ty.rec (motive_2 := fun ts =>
    Ty.anyTerms arena ts = false → Ty.anyTerms arena (ts.map (·.subst bs)) = false)
  case var n =>
    cases hit : bs.lookup n <;> simp [Ty.subst,hit]
    exact fun _ => actual n _ hit
  all_goals simp [Ty.subst,Ty.anyTerm,Ty.anyTerms,arena,Ty.inner?]
  all_goals try assumption
  case cons hd tl ph pt yes =>
    simp [Ty.anyTerms] at yes
    exact ⟨ph yes.1,pt yes.2⟩

private theorem lookup {ns : List String} {ts : List Ty} (hit : (ns.zip ts).lookup n = some ty) : ty ∈ ts := by
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  have mem : (n,ty) ∈ ns.zip ts := by rw [eq]; simp
  exact (List.of_mem_zip mem).2

private def Absent (rs : List Record) (t : Ty) :=
  t.anyTerm arena = false ∧
    (t.anyTerm named = false ∨ ∀ r ∈ rs, ∀ f ∈ r.fields, f.ty.anyTerm arena = false)

private theorem keep (ok : Records.Valid rs) (s : Absent rs parent)
    (edge : children rs parent = .ok targets) (hit : x ∈ targets) : Absent rs x := by
  cases parent
  case named n args =>
    have ds := s.2.resolve_left (by simp [Ty.anyTerm,named])
    refine ⟨?_,.inr ds⟩
    cases found : (Record.byName rs)[n]? with
    | none => simp [children,found,pure,Except.pure] at edge; subst targets; contradiction
    | some r =>
      have row : findDecl? rs Record.name n = some r := by
        simpa [Record.byName,Vive.Analysis.toMap,indexed_findDecl? ok.distinct,findDecl?,List.findM?_id] using found
      simp [children,found,pure,Except.pure] at edge
      rw [← edge,Record.fieldsAt,List.map_map] at hit
      obtain ⟨f,mem,rfl⟩ := List.mem_map.mp hit
      have clear : ∀ a ∈ args, a.anyTerm arena = false := by simpa [Ty.anyTerm,Ty.anyTerms_eq,arena] using s.1
      exact substitute f.ty (fun _ _ h => clear _ (lookup h)) (ds r (findDecl?_member row).1 f mem)
  all_goals
    simp only [children,pure,Except.pure,Except.ok.injEq] at edge
    rw [← edge] at hit
    simp at hit
  all_goals
    subst x
    simp [Absent,Ty.anyTerm,named,arena,Ty.inner?] at s ⊢
  all_goals exact s

private theorem free (ok : Records.Valid rs) (absent : Absent rs root) : ArenaFree rs root := by
  have clear {t} (seen : Stored rs [root] t) : Absent rs t := by
    induction seen with
    | root mem => rwa [List.mem_singleton.mp mem]
    | step _ edge hit ih => exact keep ok ih edge hit
  intro e hit
  have none := (clear hit).1
  simp [Ty.anyTerm,arena] at none

private def fields (rs : List Record) := rs.any fun r => r.fields.any fun f => f.ty.anyTerm arena

/-- The syntactic checks can bypass storage traversal only when no stored
    field can introduce a destination. On validated records the traversal
    terminates for every seed, including previously unseen substitutions. -/
theorem ofChecked_iff {p : Checked} (ok : Records.Valid p.records) (t : Ty) :
    (StorageInputs.Arenas.ofChecked p).contains t = false ↔ ArenaFree p.records t := by
  refine ⟨?_,checkedFree⟩
  intro h
  change (if t.anyTerm named then
    (t.anyTerm arena || fields p.records) &&
    (Ty.storedTypes (Record.byName p.records) [t]).toOption.any (·.any arena)
    else t.anyTerm arena) = false at h
  split at h
  · by_cases possible : (t.anyTerm arena || fields p.records) = true
    · obtain ⟨ts,done⟩ := Records.stored_types ok [t]
      apply (noDestinations_iff done).mp
      rw [possible,done,Bool.true_and] at h
      exact h
    · apply free ok
      have absence : t.anyTerm arena = false ∧ fields p.records = false := by simpa using possible
      exact ⟨absence.1,.inr (by simpa [fields] using absence.2)⟩
  · rename_i plain
    exact free ok ⟨h,.inl (by simpa using plain)⟩

theorem forLoans_iff {p : Checked} (ok : Records.Valid p.records) (t : Ty) :
    (StorageInputs.Arenas.forLoans p).contains t = false ↔ ArenaFree p.records t := by
  rw [contains_eq]
  exact ofChecked_iff ok t

end ViveProofs.Packages.Storage
