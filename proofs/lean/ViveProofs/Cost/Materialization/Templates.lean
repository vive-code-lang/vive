-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Materialization.Helpers
import ViveProofs.Cost.KeyRequests.Recipes
import ViveProofs.Diagnostics.KeySources.Library

/-! A program-independent library condition covers all possible scalar templates and every helper they need. All record and integer workers are synthesized directly. -/
namespace ViveProofs.Cost.Materialization

open Vive.Core KeyLower

open Keys
open KeyRequests (Concrete Recipe)
open Diagnostics.KeySources (spelling)
open Helpers (Has Closed)

namespace Library

private def kinds : List Kind := [.foldRef,.equalRef,.compareRef]
private def scalars : List Ty := [.word,.octet,.owner]

def templates := "structural_hash_pipeline" :: kinds.flatMap (fun k => scalars.map (spelling k))

structure Ready (lib : Program) : Prop where
  primary : ∀ n ∈ templates, Has lib n
  closed : Closed lib

def Available := ∃ src, Vive.Frontend.fromFiles Diagnostics.KeySources.files = .ok src ∧ Ready (Keys.recipes src.program)

instance {lib : Program} : Decidable (Ready lib) :=
  decidable_of_iff ((∀ n ∈ templates, n ∈ lib.procs.map Proc.name) ∧
    ∀ d ∈ lib.procs, ∀ n ∈ callees d, n ∈ lib.procs.map Proc.name)
    ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.primary,h.closed⟩⟩

/-- The compiler and this certificate read the same embedded source bytes. -/
def certify : Result (PLift Available) :=
  match read : Vive.Frontend.fromFiles Diagnostics.KeySources.files with
  | .error e => .error e
  | .ok src =>
    if h : Ready (Keys.recipes src.program) then .ok ⟨⟨src,read,h⟩⟩
    else .error "incomplete structural key templates"

private theorem Ready.base (r : Ready lib) (primitive : KeyRequests.Primitive k) (small : t ∈ scalars) :
    Has lib (spelling k t) := by
  have kind : k ∈ kinds := by
    cases k <;> first | solve | simp [kinds] | cases primitive.1 | exact (primitive.2 rfl).elim
  exact r.primary _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,kind,List.mem_map_of_mem small⟩))

private def Emitted (lib : Program) (read : Result (Proc × List String)) :=
  ∃ out, read = .ok out ∧ ∀ n ∈ out.2, Has lib n

private theorem leaf (d : Proc) : Emitted lib (.ok (d,[])) := ⟨_,rfl,by simp⟩

private theorem fetch (r : Ready lib) (has : Has lib n) (f : Template lib → Proc) (keep : String → Bool) :
    Emitted lib (template lib n >>= fun proc => pure (f proc,(callees proc.val).filter keep)) := by
  obtain ⟨t,got⟩ := has.read
  rw [got]
  exact ⟨_,rfl,fun _ h=>r.closed _ t.property _ (List.mem_filter.mp h).1⟩

private theorem prepare (r : Ready lib) (body_ : Recipe rs (k,t) children) :
    Emitted lib (Keys.derive lib rs k t name helper) := by
  cases body_ with
  | borrowed h => simp only [Keys.derive,h]; exact leaf _
  | fold => exact fetch r (r.primary _ List.mem_cons_self) _ _
  | record op row =>
    simp [Keys.derive,op.1,op.2,row,bind,Except.bind]
    exact leaf _
  | scalar op val =>
    cases val
    case integer =>
      simp [Keys.derive,op.1,op.2,bind,Except.bind]
      exact leaf _
    all_goals simp only [Keys.derive,op.1]
    all_goals simp only [show (k != Kind.hashRef) = true from bne_iff_ne.mpr op.2,if_true,pure_bind]
    all_goals apply fetch r
    all_goals apply r.base op
    all_goals simp [scalars]

private theorem loop {step : α → β → Result (ForInStep β)} {xs : List α}
    (each : ∀ x ∈ xs, ∀ prev, ∃ ack, step x prev = .ok ack) (start : β) :
    ∃ out, forIn xs start step = .ok out := by
  induction xs generalizing start with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    obtain ⟨ack,one⟩ := each x List.mem_cons_self start
    rw [List.forIn_cons,one]
    cases ack
    · exact ⟨_,rfl⟩
    exact ih (List.forall_mem_cons.mp each).2 _

private theorem then_ {f : α → β} (read : ∃ x, got = .ok x) : ∃ y, (got >>= fun x => pure (f x) : Result β) = .ok y := by
  obtain ⟨_,rfl⟩ := read
  exact ⟨_,rfl⟩

theorem generates {input : Thunk (Result Program)} (loaded : input.get = .ok lib) (ready : Ready lib)
    (values : ∀ key ∈ req, Concrete rs key.2) : ∃ out, generateFrom input rs req name helpers = .ok out := by
  unfold generateFrom
  split
  · exact ⟨_,rfl⟩
  simp only [pure_bind,loaded]
  apply then_
  apply loop
  rintro ⟨k,t⟩ mem ⟨ds,hs⟩
  obtain ⟨_,recipe⟩ := (values _ mem).recipe
  obtain ⟨⟨proc,demands⟩,one,known⟩ := prepare (name:=name) (helper:=helpers) ready recipe
  obtain ⟨more,got⟩ := Helpers.included ready.closed known hs
  simp only [one,got,bind,Except.bind]
  exact ⟨_,rfl⟩

theorem supplied (library_ : Available) (values : ∀ key ∈ req, Concrete rs key.2) :
    ∃ out, generate rs req name helpers = .ok out := by
  obtain ⟨src,read,ready⟩ := library_
  apply generates ?_ ready values
  change ((Vive.Frontend.fromFiles Diagnostics.KeySources.files).map (fun d => Keys.recipes d.program)) = _
  rw [read];rfl

end Library

end ViveProofs.Cost.Materialization
