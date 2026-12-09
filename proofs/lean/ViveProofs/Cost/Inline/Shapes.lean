-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Inline
import Vive.Core.IR.Program
import Vive.Core.Result.Lists

/-! An inline layout is well founded when its immediate stored types are. The parameter flags emitted by the checker suffice to instantiate the layout at any argument tuple. -/
namespace ViveProofs.Cost.Inline

open Vive.Core Vive.Core.Check.Inline

def stored (rs : List Record) : Ty → List Ty
  | .array _ t | .arrayPrefix _ t | .ref t | .slice t => [t]
  | .named name args => match findDecl? rs Record.name name with
    | none => []
    | some r => (r.fieldsAt args).map Field.ty
  | _ => []

def Sized (rs : List Record) := Acc (fun child parent => child ∈ stored rs parent)
def Layouts (rs : List Record) := ∀ t, Sized rs t

theorem leaf (empty : stored rs t = []) : Sized rs t := .intro _ (by simp [empty])

theorem unary (one : stored rs t = [v]) (below : Sized rs v) : Sized rs t := by
  refine .intro _ ?_
  intro x m
  change x ∈ stored rs t at m
  rw [one] at m
  rw [List.mem_singleton.mp m]
  exact below

theorem nominal (found : findDecl? rs Record.name n = some r) (valid : ∀ f ∈ r.fields, Sized rs (f.ty.subst (r.params.zip args))) :
    Sized rs (.named n args) := by
  refine .intro _ ?_
  intro x m
  change x ∈ stored rs (.named n args) at m
  simp only [stored,found,Record.fieldsAt,List.map_map,List.mem_map] at m
  obtain ⟨f,h,rfl⟩ := m
  exact valid _ h

def Chosen (rs : List Record) (flags : List Bool) (types : List Ty) :=
  ∀ t, (true,t) ∈ flags.zip types → Sized rs t

def Header (rs : List Record) (name : String) (flags : List Bool) :=
  ∀ ts, Chosen rs flags ts → Sized rs (.named name ts)

def Sound (rs : List Record) (known : Known) := ∀ n picks, known[n]? = some picks → Header rs n picks

def Bound (rs : List Record) (vars : List String) (binds : List (String × Ty)) :=
  ∀ n ∈ vars, ∀ v, binds.lookup n = some v → Sized rs v

theorem Bound.get (h : Bound rs vars binds) (mem : n ∈ vars) : Sized rs ((binds.lookup n).getD (.var n)) := by
  cases v : binds.lookup n
  · exact leaf rfl
  exact h _ mem _ v

private theorem skip (h : Chosen rs flags ts) : Chosen rs (false::flags) (t::ts) := by simpa [Chosen] using h

private theorem take_ (ok : Sized rs t) (h : Chosen rs flags ts) : Chosen rs (true::flags) (t::ts) := by
  intro x p
  rcases List.mem_cons.mp p with hit | m
  · rw [(Prod.mk.inj hit).2]; exact ok
  exact h _ m

mutual
  theorem sized (source : Sound rs known) (h : params known t = .ok vars) (bound : Bound rs vars binds) :
      Sized rs (t.subst binds) := by
    cases t <;> simp only [Ty.subst] <;> try {apply leaf; rfl}
    case var n =>
      rw [params] at h
      cases h
      exact bound.get List.mem_cons_self
    case named n ts =>
      rw [params] at h
      split at h <;> try contradiction
      rename_i selected found
      exact source n _ found _ (chosen source h bound)
    all_goals
      rw [params] at h
      refine unary ?_ (sized source h bound)
      rfl
  termination_by sizeOf t

  theorem chosen (source : Sound rs known) (h : arguments known ts flags = .ok vars) (bound : Bound rs vars binds) :
      Chosen rs flags (ts.map fun t => t.subst binds) := by
    cases ts with
    | nil => simp [Chosen]
    | cons t ts =>
      cases flags with
      | nil => simp [Chosen]
      | cons flag rest =>
        cases flag <;> rw [arguments] at h
        · exact skip (chosen source h bound)
        obtain ⟨xs,head,h⟩ := Result.bind_ok h
        obtain ⟨ys,tail,h⟩ := Result.bind_ok h
        cases h
        exact take_ (sized source head (List.forall_mem_append.mp bound).1) (chosen source tail (List.forall_mem_append.mp bound).2)
  termination_by sizeOf ts
end

theorem lookup {v : Ty} {bs : List (String × Ty)} (h : bs.lookup n = some v) : (n,v) ∈ bs := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem binding {flag : String → Bool} {ps : List String} (s : Chosen rs (ps.map flag) ts) (needed : flag n) (hit : (ps.zip ts).lookup n = some ty) :
    Sized rs ty := by
  apply s
  rw [List.zip_map_left]
  exact List.mem_map.mpr ⟨(n,ty),lookup hit,by simp [needed]⟩

/-- Flags computed from a declaration justify its inline layout at
    every tuple whose selected arguments have well-founded layouts. -/
theorem inspected_header (found : findDecl? rs Record.name r.name = some r)
    (known_ : Sound rs table) (h : inspect table r = .ok flags) : Header rs r.name flags := by
  obtain ⟨groups,read,run⟩ := Result.bind_ok h
  cases run
  intro ts pick
  apply nominal found
  intro f m
  obtain ⟨vars,uses,seen⟩ := Result.mapM_keeps read m
  apply sized known_ seen
  intro n yes v hit
  have mark : n ∈ groups.flatten := List.mem_flatten.mpr ⟨_,uses,yes⟩
  exact binding pick (by simpa using mark) hit

end ViveProofs.Cost.Inline
