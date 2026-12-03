-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Target

/-! Physical representations of lexical bindings at a statement boundary.
    Shadowed variables retain their original homes until the inner scope
    ends. Each reachable value belongs to its own declared domain. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.IR Core.Reference

def verifyAll {P : α → Prop} (check : (x : α) → Result (PLift (P x))) :
    (xs : List α) → Result (PLift (∀ x ∈ xs, P x))
  | [] => .ok ⟨by simp⟩
  | x::xs => do
    let p ← check x
    let q ← verifyAll check xs
    return ⟨List.forall_mem_cons.mpr ⟨p.down,q.down⟩⟩

structure Home where
  arg : Arg
  domain : Domain

def atHome (slots : Slots) (w : UInt64) : Arg → Prop
  | .lit t => t = w
  | .reg i => slots[i]? = some (some (.word w))

theorem Bank.home {b : Bank} (ok : b.holds v slots) (read : b.arg a = some t) : atHome slots (t.eval v) a := by
  cases a with
  | lit k => cases read; rfl
  | reg i => exact Bank.value ok read

def Inputs.ofSlots (slots : Slots) : Inputs := fun i =>
  match slots[i]? with
  | some (some (.word w)) => w
  | _ => 0

private theorem of_home (h : atHome slots w a) : (Term.ofArg a).eval (.ofSlots slots) = w := by
  cases a with
  | lit k => exact h
  | reg i =>
    unfold atHome at h
    simp [Term.ofArg,Term.eval,Inputs.ofSlots,h]

abbrev Layout := Scope Home

inductive Located (slots : Slots) : Layout → Scope → Prop where
  | nil : Located slots [] []
  | cons (home : atHome slots w h.arg) (valid : h.domain.contains w)
      (tail : Located slots l vars) : Located slots ((n,h)::l) ((n,w)::vars)

def Layout.terms (l : Layout) : Scope Term := l.mapValues (fun h => Term.ofArg h.arg)

theorem Located.terms (loc : Located slots l vars) : (Layout.terms l).eval (.ofSlots slots) = vars := by
  induction loc with
  | nil => rfl
  | cons home _ _ ih =>
    simp only [Layout.terms,Scope.eval,Scope.mapValues,List.map_cons,of_home home]
    exact congrArg (List.cons _) ih

def Layout.state (result : Nat) : Layout → State
  | [] => ⟨[],fun i => if i = result then .vacant else .unknown⟩
  | (_,h) :: xs =>
    let prior := Layout.state result xs
    let bank := match h.arg with
      | .reg i => prior.bank.put i (.word (.input i))
      | .lit _ => prior.bank
    ⟨h.domain.tests (Term.ofArg h.arg) ++ prior.facts,bank⟩

theorem Located.state (loc : Located slots l vars) (size : slots.size = width) (fresh : slots[dst]? = some none) :
    (Layout.state dst l).Valid (.ofSlots slots) slots width := by
  induction loc with
  | nil =>
    exact ⟨by simp [Layout.state,Facts.holds], fun i => by
      dsimp [Layout.state]
      split <;> simp_all [Cell.holds],size⟩
  | @cons w _ _ _ h home valid _ ih =>
    refine ⟨?_,?_,size⟩
    · intro t hit
      rcases List.mem_append.mp hit with before|after
      · exact (Domain.tests_iff _ _).mpr (by rwa [of_home home]) t before
      · exact ih.facts t after
    · intro i
      rcases h with ⟨arg,d⟩
      cases arg with
      | lit _ => exact ih.bank i
      | reg j =>
        by_cases eq : i = j
        · subst i
          dsimp [atHome] at home
          simp [Layout.state,Bank.put,Cell.holds,Term.eval,Inputs.ofSlots,home]
        · simpa only [Layout.state,Bank.put,if_neg eq] using ih.bank i

def State.same (s : State) (x y : Term) : Result (PLift (Fact s.facts fun v => x.eval v = y.eval v)) := do
  let some eq := s.facts.prove ⟨.equal,x,y⟩ | throw "different symbolic values"
  return ⟨fun v hv => UInt64.toNat_inj.mp (eq.down v hv)⟩

def State.inside (s : State) (x : Term) (d : Domain) :
    Result (PLift (Fact s.facts fun v => d.contains (x.eval v))) := do
  let some ⟨true,h⟩ := within? s.facts x d | throw "unproved local domain"
  return ⟨fun v hv => (h v hv).mpr rfl⟩

def State.locates (s : State) (l : Layout) (vars : Scope Term) : Prop :=
  ∀ {v slots width}, s.Valid v slots width → Located slots l (vars.eval v)

def State.locate (s : State) : (l : Layout) → (vars : Scope Term) → Result (PLift (s.locates l vars))
  | [], [] => .ok ⟨fun _ => .nil⟩
  | (n,h)::l,(m,x)::vars => do
    if names : n = m then
      let ⟨y,read⟩ ← s.bank.operand h.arg
      let same ← s.same x y
      let valid ← s.inside x h.domain
      let tail ← s.locate l vars
      return ⟨fun {v} _ _ hv => by
        subst m
        exact .cons (by rw [same.down v hv.facts]; exact Bank.home hv.bank read)
          (valid.down v hv.facts) (tail.down hv)⟩
    throw s!"expected binding '{n}', found '{m}'"
  | _, _ => .error "lexical scopes have different lengths"

end Vive.Compiler.Correspondence.Lexical
