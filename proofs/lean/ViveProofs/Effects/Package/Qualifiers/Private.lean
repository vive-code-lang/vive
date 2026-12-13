-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Claims.Issued
import ViveProofs.CoreSyntax.Types.Declaration

/-! Every private declaration name supplied by a raw source or a
    private frame procedure is a simple identifier. In particular
    it cannot coincide with a qualified imported value name. -/
namespace ViveProofs.Effects.Package.Qualifiers
open Vive.Surface Vive.Surface.Package
open Claims (Names Procedure)
open LocalUnits (FileScope fileScope)
open Symbols (Simple)
open Vive.Core.Result (bind_ok)
open Std (HashMap)

def Keys (p : String → Prop) (ns : Claims.Names) := ∀ n ∈ ns, p n

def Sources (p : String → Prop) (src : ParsedModule) := ∀ d ∈ src.declarations, Procedure d → p d.name.text

theorem simple (labels : Labels u) : Sources Simple u := by
  rintro d mem ⟨_,eq⟩
  exact labels d mem d.name.text (by simp [ViveProofs.Parser.Declarations.namesOf,Vive.Surface.Parser.entries,eq])

theorem Keys.insert (existing : Keys p ns) (fresh : p n) : Keys p (ns.insert n id_) := by
  intro k has
  rcases HashMap.mem_insert.mp has with eq|old
  · cases eq_of_beq eq; exact fresh
  · exact existing k old

theorem traversal {xs : List α} {act : α → β → Id (ForInStep β)} {p : β → Prop}
    (step : ∀ d ∈ xs, ∀ prev, p prev → ∃ out, act d prev = .yield out ∧ p out) (initial : p base) :
    p (Id.run (forIn xs base act)) := by
  induction xs generalizing base with
  | nil => exact initial
  | cons d ds ih =>
    obtain ⟨next,eq,valid⟩ := step d (.head _) _ initial
    rw [List.forIn_cons,eq]
    exact ih (fun _ hit => step _ (.tail _ hit)) valid

theorem keys (read : Sources p u) : Keys p (unitNames m file u) := by
  unfold unitNames
  simp only [bind_pure,←Array.forIn_toList]
  refine traversal (p := Keys p) ?_ (by simp [Keys])
  intro d mem prev ok
  cases eq : d.value <;> simp only [eq,Bool.false_eq_true,↓reduceIte] <;> try exact ⟨prev,rfl,ok⟩
  repeat' first
    | split
    | exact ⟨prev,rfl,ok⟩
    | exact ⟨_,rfl,ok.insert (read d (Array.mem_toList.mp mem) ⟨_,eq⟩)⟩

theorem frame_name (ok : Frame.Callable.ofProcedure line proc = .ok (name,c)) : Simple name := by
  unfold Frame.Callable.ofProcedure at ok
  obtain ⟨_,read,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Except.ok.inj ok)
  obtain ⟨_,_,_,_,raw,_⟩ := CoreSyntax.Types.declaredProc_iff.mp read
  exact Symbols.lexical (CoreSyntax.Types.Head.name raw)

private theorem frame {xs : Array α} {act : α → β → Result (ForInStep β)} {p : β → Prop}
    (ok : forIn xs init_ act = .ok out) (base : p init_)
    (step : ∀ row a b, p a → act row a = .ok b → ∃ z, b = .yield z ∧ p z) : p out := by
  rw [←Array.forIn_toList] at ok
  generalize xs.toList = rows at ok
  induction rows generalizing init_ with
  | nil => cases ok; exact base
  | cons d ds ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨_,run,ok⟩ := bind_ok ok
    obtain ⟨z,rfl,keep⟩ := step d init_ _ base run
    exact ih keep ok

theorem file_names (labels : Labels u) (ok : fileScope i m file u = .ok v) :
    v.names.scope = i.scope ∧ v.names.owner = m ∧ v.names.file = file.disk ∧ Keys Simple v.names.privateNames := by
  have base := keys (m := m) (file := file.disk) (simple labels)
  unfold fileScope at ok
  cases hit : file.framed <;> simp only [hit,pure_bind] at ok
  · cases ok; exact ⟨rfl,rfl,rfl,base⟩
  obtain ⟨_,step,ok⟩ := bind_ok ok
  cases ok
  refine ⟨rfl,rfl,rfl,?_⟩
  refine frame (p := fun x => Keys Simple x.2) step base ?_
  intro row a b prior act
  split at act
  · split at act
    · obtain ⟨⟨_,_⟩,read,act⟩ := bind_ok act
      exact ⟨_,(Except.ok.inj act).symm,prior.insert (frame_name read)⟩
    · exact ⟨a,(Except.ok.inj act).symm,prior⟩
  · exact ⟨a,(Except.ok.inj act).symm,prior⟩

end ViveProofs.Effects.Package.Qualifiers
