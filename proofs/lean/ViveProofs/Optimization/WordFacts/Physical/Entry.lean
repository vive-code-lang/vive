-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Landing
import ViveProofs.Optimization.WordFacts.Physical.Edge

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference (Slots)

def direct (c : Context) (v : SSA.Value) : Bool :=
  match v with
  | .literal _ => false
  | .input i => c.formals[i]?.join.isNone
  | .param .. => c.params[v]?.isNone
  | .result pc _ true => match c.p.graph.sites[pc]!.instruction with
    | .step op .. => !relevant op
    | _ => true
  | _ => true

private theorem direct_value (h : direct c v) : Origin c v x := by
  apply Origin.create
  unfold direct at h
  unfold Evidence
  split at h <;> try contradiction
  · intro _ k
    rw [k] at h; contradiction
  · intro _ k
    rw [k] at h; contradiction
  · intro op y n hit
    rw [hit] at h
    change (!relevant op) = true at h
    unfold Calculates
    split <;> first | contradiction | trivial | skip
    intro converted
    simp [relevant,converted] at h
  · split <;> simp_all

private def unguarded (c : Context) (e : Edge) (key : SSA.Value) := match e with
  | .entry => true
  | .from pc _ => (sitePredicate c pc key).isNone && (edgePredicate c.p e key).isNone

private theorem unguarded_value (h : unguarded c e v) : Guarded c e v x := by
  cases e
  · trivial
  · simp only [unguarded,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
    exact ⟨h.1.symm ▸ unrestricted,h.2.symm ▸ unrestricted⟩

/-- An unguarded incoming definition that permits every word also
makes the join's interval and masks uninformative. -/
def unconstrained (c : Context) (v : SSA.Value) :=
  direct c v || match v with
    | .param .. => c.params[v]?.any fun p =>
        p.incoming.any fun (e,w) => direct c w && unguarded c e w
    | _ => false

theorem unbounded (h : unconstrained c v) : Origin c v x := by
  rcases Bool.or_eq_true_iff.mp h with ready | parent
  · exact direct_value ready
  split at parent <;> try contradiction
  apply Origin.create
  intro p seen
  simp only [seen,Option.any_some,List.any_eq_true] at parent
  obtain ⟨⟨e,w⟩,mem,ok⟩ := parent
  exact ⟨e,w,mem,direct_value (Bool.and_eq_true_iff.mp ok).1,unguarded_value (Bool.and_eq_true_iff.mp ok).2⟩

def automatic (c : Context) (d : Need) := match d.claim with
  | .value _ v => unconstrained c v && (sitePredicate c d.pc v).isNone
  | _ => false

theorem automatic_value (h : automatic c d) : d.holds c s := by
  obtain ⟨pc,claim⟩ := d
  cases claim <;> try contradiction
  simp only [automatic,Bool.and_eq_true,Option.isNone_iff_eq_none] at h
  exact fun _ _ => ⟨unbounded h.1,h.2.symm ▸ unrestricted⟩

def Admits (c : Context) (s : Slots) :=
  ∀ i n x, c.formals[i]?.join = some n → Has s i x → x = n

def Starts (c : Context) (need : Need) := ∀ s, Admits c s → need.holds c s

theorem start_input (adm : Admits c s) (live : Has s i x) : Supplied c .entry (.input i) x :=
  ⟨.create (fun _ h => adm _ _ _ h live),trivial⟩

private def startValue (c : Context) (pc slot : Nat) (key : SSA.Value) : Option (PLift (Starts c (.value pc slot key))) := do
  let ⟨src,landed⟩ ← land c pc key .entry
  if input_ : src = .input slot then
    return ⟨fun _ adm _ got => landed _ (input_.symm ▸ start_input adm got)⟩
  if free : unconstrained c src then
    return ⟨fun _ _ x _ => landed x ⟨unbounded free,trivial⟩⟩
  if known : (c.formals[slot]?.join.map SSA.Value.literal) = some src then
    return ⟨by
      obtain ⟨n,seen,rfl⟩ := Option.map_eq_some.mp known
      exact fun _ adm x got => landed x ⟨.create (adm _ _ _ seen got),trivial⟩⟩
  none

def start (c : Context) : (need : Need) → Option (PLift (Starts c need))
  | ⟨pc,.value slot key⟩ => startValue c pc slot key
  | ⟨_,.sum ..⟩ => none
  | ⟨_,.equal (.reg i) (.lit n)⟩ =>
    if h : c.formals[i]?.join = some n then
      some ⟨fun _ adm _ _ got out => (adm i n _ h got).trans (Except.ok.inj out)⟩
    else none
  | ⟨_,.equal a b⟩ => if h : a = b then some ⟨by subst b; exact fun s _ => Same.self s a⟩ else none

end ViveProofs.Optimization.WordFacts.Physical
