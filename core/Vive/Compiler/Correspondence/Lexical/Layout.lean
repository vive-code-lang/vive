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
  places : List Arg
  shape : Shape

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

def Valuation.ofSlots (slots : Slots) (roots : Roots) : Valuation := ⟨Inputs.ofSlots slots,roots⟩

private theorem of_home (h : atHome slots w a) : (Term.ofArg a).eval (.ofSlots slots) = w := by
  cases a with
  | lit k => exact h
  | reg i =>
    unfold atHome at h
    simp [Term.ofArg,Term.eval,Inputs.ofSlots,h]

def represents (slots : Slots) : List Arg → Packet → Prop
  | [],[] => True
  | a::args,w::ws => atHome slots w a ∧ represents slots args ws
  | _,_ => False

private def term (b : Bank) (a : Arg) := (b.arg a).getD (Term.ofArg a)

private theorem term_ok {b : Bank} (home : atHome slots w a)
    (valid : b.holds (.ofSlots slots roots) slots) : (term b a).eval (.ofSlots slots) = w := by
  cases arg : b.arg a with
  | none => simp [term,arg,of_home home]
  | some t =>
    have eq := (of_home (Bank.home valid arg)).symm.trans (of_home home)
    change t.eval (Inputs.ofSlots slots) = w at eq
    simp [term,arg,eq]

private theorem read_terms {f : Arg → Term}
    (at_ : ∀ a w, atHome slots w a → (f a).eval (.ofSlots slots) = w)
    (home : represents slots args ws) : Terms.eval (.ofSlots slots) (args.map f) = ws := by
  induction args generalizing ws with
  | nil => cases ws <;> first | rfl | cases home
  | cons a args ih =>
    cases ws with
    | nil => cases home
    | cons w ws =>
      simp only [Terms.eval,List.map_cons,at_ _ _ home.1]
      exact congrArg (List.cons w) (ih home.2)

abbrev Layout := Scope Home

inductive Located (slots : Slots) : Layout → Scope → Prop where
  | nil : Located slots [] []
  | cons (home : represents slots h.places ws) (valid : h.shape.contains ws)
      (tail : Located slots l vars) : Located slots ((n,h)::l) ((n,ws)::vars)

def Layout.terms (l : Layout) (b : Bank) : Scope Terms := l.mapValues (·.places.map (term b))

theorem Located.terms {b : Bank} (loc : Located slots l vars) (valid : b.holds (.ofSlots slots roots) slots) :
    (Layout.terms l b).eval (.ofSlots slots) = vars := by
  induction loc with
  | nil => rfl
  | cons home _ _ ih =>
    have words := read_terms (f := term b) (fun _ _ a => term_ok a valid) home
    simp only [Layout.terms,Scope.eval,Scope.mapValues,List.map_cons,words]
    exact congrArg (List.cons _) ih

private def bindPlaces (b : Bank) : List Arg → Bank
  | [] => b
  | .reg i :: xs => (bindPlaces b xs).put i (.word (.input i))
  | .lit _ :: xs => bindPlaces b xs

private theorem bound (h : Bank.holds b (.ofSlots slots roots) slots) (live : represents slots args ws) :
    (bindPlaces b args).holds (.ofSlots slots roots) slots := by
  induction args generalizing ws with
  | nil => exact h
  | cons a args ih =>
    cases ws with
    | nil => cases live
    | cons w ws =>
      have prior := ih live.2
      cases a with
      | lit _ => exact prior
      | reg j =>
        intro i
        by_cases eq : i = j
        · subst i
          have home : slots[j]? = some (some (.word w)) := live.1
          simp [bindPlaces,Bank.put_at,Cell.holds,Term.eval,Valuation.ofSlots,Inputs.ofSlots,home]
        · simpa only [bindPlaces,Bank.put_at,if_neg eq] using prior i

private def places (width : Nat) : Layout → Bank
  | [] => .ofFn width (fun _ => .unknown)
  | (_,h) :: xs => bindPlaces (places width xs) h.places

def Layout.initial (width : Nat) (l : Layout) : State := ⟨.empty,places width l,[]⟩

theorem Located.initial (loc : Located slots l vars) (size : slots.size = width) :
    (Layout.initial width l).Valid (.ofSlots slots roots) slots width := by
  refine ⟨Facts.empty_valid,?_,size,by simp [Layout.initial,Measures.valid]⟩
  change (places width l).holds _ _
  induction loc with
  | nil => exact Bank.ofFn_holds (fun _ => True.intro)
  | cons home _ _ ih => exact bound ih home

private def bindRow (s : State) (h : Home) (row : Row) : State :=
  {s with facts := s.facts.includeAll (row.tests (h.places.map (term s.bank)))}

/-- A binding's value is read through its proven aliases. Attach its
    domain facts to those terms, including a row for each possible tag. -/
def Layout.states (base : State) : Layout → List State
  | [] => [base]
  | (_,h) :: xs => (states base xs).flatMap fun s => h.shape.rows.map (bindRow s h)

theorem Located.states (loc : Located slots l vars) (start : State.Valid base (.ofSlots slots roots) slots width) :
    ∃ s ∈ Layout.states base l, s.Valid (.ofSlots slots roots) slots width := by
  induction loc with
  | nil => exact ⟨_,List.mem_cons_self ..,start⟩
  | @cons ws _ _ _ h home valid _ ih =>
    obtain ⟨s,mem,v⟩ := ih
    obtain ⟨r,branch,hits⟩ := valid
    have t := read_terms (fun _ _ ok => term_ok ok v.bank) home
    refine ⟨bindRow s h r,List.mem_flatMap.mpr ⟨s,mem,List.mem_map.mpr ⟨r,branch,rfl⟩⟩,?_,v.bank,v.size,v.measured⟩
    exact Facts.includes v.facts (Row.assume (by dsimp only [Valuation.ofSlots]; rwa [t]))

def State.same (s : State) (x y : Term) : Result (PLift (Fact s.facts fun v => x.eval v = y.eval v)) := do
  let some eq := s.facts.prove ⟨.equal,x,y⟩ | throw "different symbolic values"
  return ⟨fun v hv => UInt64.toNat_inj.mp (eq.down v hv)⟩

def State.inside (s : State) (xs : Terms) (d : Shape) :
    Result (PLift (Fact s.facts fun v => d.contains (xs.eval v))) := do
  let some ⟨true,h⟩ := d.admits? s.facts xs | throw "unproved value shape"
  return ⟨fun v hv => (h v hv).mpr rfl⟩

def State.matchPlaces (s : State) : (places : List Arg) → (ts : Terms) →
    Result (PLift (∀ {v slots width}, s.Valid v slots width → represents slots places (ts.eval v)))
  | [],[] => .ok ⟨fun _ => True.intro⟩
  | a::args,x::xs => do
    let ⟨y,read⟩ ← s.bank.operand a
    let eq ← s.same x y
    let rest ← s.matchPlaces args xs
    return ⟨fun {v} _ _ hv => ⟨by rw [eq.down v hv.facts]; exact Bank.home hv.bank read,rest.down hv⟩⟩
  | _,_ => .error "physical and logical values have different widths"

def State.locates (s : State) (l : Layout) (vars : Scope Terms) : Prop :=
  ∀ {v slots width}, s.Valid v slots width → Located slots l (vars.eval v)

def State.locate (s : State) : (l : Layout) → (vars : Scope Terms) → Result (PLift (s.locates l vars))
  | [], [] => .ok ⟨fun _ => .nil⟩
  | (n,h)::l,(m,x)::vars => do
    if names : n = m then
      let home ← s.matchPlaces h.places x
      let valid ← s.inside x h.shape
      let tail ← s.locate l vars
      return ⟨fun {v} _ _ hv => by
        subst m
        exact .cons (home.down hv)
          (valid.down v hv.facts) (tail.down hv)⟩
    throw s!"expected binding '{n}', found '{m}'"
  | _, _ => .error "lexical scopes have different lengths"

end Vive.Compiler.Correspondence.Lexical
