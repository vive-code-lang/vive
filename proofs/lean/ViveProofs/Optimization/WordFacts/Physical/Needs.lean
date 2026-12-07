-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.TreeMap.Lemmas
import ViveProofs.Optimization.WordFacts.Physical.Slots

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference (Slots)

inductive Claim where
  | value (slot : Nat) (key : SSA.Value)
  | equal (a b : Arg)
  | sum (producer : Nat) (left : Bool) (part total : Arg)
  deriving Repr, DecidableEq, Hashable

structure Need where
  pc : Nat
  claim : Claim
  deriving Repr, DecidableEq, Hashable

instance : BEq Need := instBEqOfDecidableEq
def Need.value (pc slot : Nat) (key : SSA.Value) : Need := ⟨pc,.value slot key⟩
def Need.equal (pc : Nat) (a b : Arg) : Need := ⟨pc,.equal a b⟩

def Need.sum (pc producer : Nat) (left : Bool) (part total : Arg) : Need := ⟨pc,.sum producer left part total⟩

def Summed (c : Context) (producer : Nat) (s : Slots) (part total : Arg) :=
  ∀ d u v i j, c.p.graph.sites[producer]!.instruction = .step (.bin .add d u v) i j →
    ∀ x y, Reference.readArg s part = .ok x → Reference.readArg s total = .ok y → Sum (Origin c) u v x y

def Same (s : Slots) (a b : Arg) := ∀ x y, Reference.readArg s a = .ok x → Reference.readArg s b = .ok y → x = y
theorem Same.self (s : Slots) (a : Arg) : Same s a a := fun _ _ l r => Except.ok.inj (l.symm.trans r)

def Need.holds (c : Context) (s : Slots) (d : Need) := match d.claim with
  | .value i v => ∀ x, Has s i x → At c d.pc v x
  | .equal a b => Same s a b
  | .sum prod _ part total => Summed c prod s part total

def Present (c : Context) (pc : Nat) (s : Slots) (needs : List Need) := ∀ d ∈ needs, d.pc = pc → d.holds c s

theorem Present.weaken (h : Present c pc s needs) (sub : ∀ n ∈ xs, n ∈ needs) : Present c pc s xs :=
  fun n hit => h n (sub n hit)

private def use (pc : Nat) (site : Site) : Word → Option Need
  | .use v => some (.value pc (site.homeOf v) v)
  | _ => none

def inputs (pc : Nat) (site : Site) (op : WordOp) := (Memo.operands op).filterMap (use pc site)

theorem read (h : Present c pc s (inputs pc site op)) (var : w ∈ Memo.operands op) (got : ReadsAt site s w x) :
    Reads (At c pc) w x := by
  cases w with
  | use v => exact h _ (List.mem_filterMap.mpr ⟨_,var,rfl⟩) rfl x got
  | literal n => exact (Except.ok.inj got).symm
  | load _ => trivial

theorem unguard (h : Reads (At c pc) w x) : Reads (Origin c) w x := by cases w <;> first | exact h | exact h.1

theorem result (held : Present c pc s (inputs pc site op)) (got : Calculates (ReadsAt site s) slot op z) :
    Calculates (Reads (Origin c)) slot op z := by
  have read_ (w) (mem : w ∈ Memo.operands op) (x) (h : ReadsAt site s w x) := unguard (read held mem h)
  unfold Calculates at *
  split at got <;> try exact got
  · exact read_ _ (.head _) _ got
  · obtain ⟨x,a,eq⟩ := got
    exact ⟨x,read_ _ (.head _) _ a,eq⟩
  · obtain ⟨x,y,a,b,rest⟩ := got
    exact ⟨x,y,read_ _ (.tail _ (.head _)) _ a,read_ _ (.head _) _ b,rest⟩
  · obtain ⟨x,y,a,b,rest⟩ := got
    exact ⟨x,y,read_ _ (.tail _ (.head _)) _ a,read_ _ (.head _) _ b,rest⟩
  · obtain ⟨x,y,a,b,rest⟩ := got
    refine ⟨x,y,read_ _ (.tail _ (.tail _ (.tail _ (.head _)))) _ a,read_ _ (.tail _ (.tail _ (.head _))) _ b,read_ _ ?_ _ rest.1,rest.2⟩
    split <;> first | exact .head _ | exact .tail _ (.head _)

def homes (g : Graph) (pc : Nat) :=
  List.range g.fixedInputs.size ++ ((g.values[pc]?).getD {}).toList.map Prod.fst

theorem home {g : Graph} (h : g.valueAt? pc slot = some v) : slot ∈ homes g pc := by
  obtain ⟨row,at_,given⟩ := Option.bind_eq_some.mp h
  unfold valueIn at given
  split at given
  · rename_i fixed
    apply List.mem_append_left
    apply List.mem_range.mpr
    by_cases wrong : slot < g.fixedInputs.size
    · exact wrong
    simp [Array.getElem?_eq_none (Nat.le_of_not_gt wrong)] at fixed
  · apply List.mem_append_right
    rw [at_]
    exact List.mem_map.mpr ⟨(slot,v),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr given,rfl⟩

def bindings (g : Graph) (pc : Nat) : List Need :=
  (homes g pc).filterMap fun i => (g.valueAt? pc i).map (Need.value pc i)

def relation (g : Graph) (pc : Nat) : List Need :=
  let site := g.sites.getD pc default
  match site.instruction with
  | .step (.cmp _ a b) .. =>
    match b with
    | .use (.result src _ true) =>
      match g.sites[src]!.instruction with
      | .step (.bin .add _ u v) .. =>
        if sameValue a u || sameValue a v then
          [.sum pc src (sameValue a u) (site.lowerWord a) (site.lowerWord b)] else []
      | _ => []
    | _ => []
  | _ => []

def requests (g : Graph) (pc : Nat) :=
  let site := g.sites.getD pc default
  bindings g pc ++ relation g pc ++ match site.instruction with
    | .step op .. => inputs pc site op
    | _ => []

theorem Present.occupies (h : Present c pc s (requests c.p.graph pc)) (got : Has s i x) : Occupies c pc i x := by
  intro v found
  have e : (Need.value pc i v) ∈ bindings c.p.graph pc :=
    List.mem_filterMap.mpr ⟨i,home found, by simp [found]⟩
  exact h _ (List.mem_append_left _ (List.mem_append_left _ e)) rfl x got

theorem Present.inputs (h : Present c pc s (requests c.p.graph pc)) (site : c.p.graph.sites[pc]!.instruction = .step op y n) :
    Present c pc s (inputs pc c.p.graph.sites[pc]! op) := by
  unfold requests at h
  simp only [←Array.getElem!_eq_getD,site] at h
  exact h.weaken fun _ mem => List.mem_append_right _ mem

theorem Present.tracks (h : Present c pc s (requests c.p.graph pc))
    (ins : c.p.graph.sites[pc]!.instruction = .step (.cmp cmp a b) y n)
    (l : ReadsAt c.p.graph.sites[pc]! s a x) (r : ReadsAt c.p.graph.sites[pc]! s b z) :
    Tracks c a b x z := by
  intro src k u v d i j right sum ref
  let site := c.p.graph.sites[pc]!
  have need : Need.sum pc src (sameValue a u) (site.lowerWord a) (site.lowerWord b) ∈ relation c.p.graph pc := by
    unfold relation
    simp only [←Array.getElem!_eq_getD,ins,right,sum,ref,↓reduceIte]
    exact .head _
  exact h _ (List.mem_append_left _ (List.mem_append_right _ need)) rfl _ _ _ _ _ sum _ _ l r

end ViveProofs.Optimization.WordFacts.Physical
