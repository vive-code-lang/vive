-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Derivation
import Vive.Core.SSA.Substitution
import Vive.Core.SSA.Values
import Std.Data.TreeMap.Lemmas

/-! The sparse memo table retains the derivation of each queried name.
    At the end of a walk the table undergoes one shared substitution
    built from the ordered, predecessor-labelled block parameters. -/
namespace Vive.Core.SSA.Builder

private theorem empty_row (i : Nat) : (default : Std.TreeMap Nat Value)[i]? = none := Std.TreeMap.getElem?_emptyc

theorem row_lookup (vs : Values) (pc slot : Nat) : vs[pc]![slot]? = vs.lookup pc slot := by
  simp only [getElem!_def,Values.lookup]
  cases vs[pc]? <;> first | rfl | exact empty_row slot

private theorem written (vs : Values) (pc slot k i : Nat) (v : Value)
    (found : (vs.record pc slot v)[k]![i]? = some x) :
    (k = pc ∧ i = slot ∧ x = v) ∨ vs[k]![i]? = some x := by
  rw [row_lookup,Values.lookup,Values.record,Array.getElem?_modify] at found
  by_cases same : pc = k
  case neg =>
    right
    rw [row_lookup,Values.lookup]
    simpa [same] using found
  subst k
  cases at_ : vs[pc]? <;> simp only [if_true,at_,Option.map_some,Option.bind_some,Std.TreeMap.getElem?_insert] at found
  · contradiction
  rename_i row
  change (row.insert slot v)[i]? = some x at found
  rw [Std.TreeMap.getElem?_insert] at found
  split at found
  · rename_i eq
    exact .inl ⟨rfl,(Std.LawfulEqCmp.eq_of_compare eq).symm,Option.some.inj found.symm⟩
  right
  simpa [getElem!_def,at_] using found

abbrev Stored (cfg : CFG) := {vs : Values // ∀ pc i v, vs[pc]![i]? = some v → Named cfg pc i v}

def Stored.empty (size : Nat) : Stored cfg :=
  ⟨Array.replicate size {},by
    intro pc i v hit
    rw [row_lookup,Values.lookup,Array.getElem?_replicate] at hit
    split at hit <;> simp at hit⟩

@[inline] def Stored.find (s : Stored cfg) (pc i : Nat) : Option (Name cfg pc i) :=
  match h : s.val[pc]![i]? with
  | none => none
  | some v => some ⟨v,s.2 pc i v h⟩

@[inline] def Stored.record (s : Stored cfg) (pc slot : Nat) (value : Name cfg pc slot) : Stored cfg :=
  ⟨s.1.record pc slot value.val,by
    intro k i x found
    rcases written _ _ _ _ _ _ found with ⟨rfl,rfl,rfl⟩ | prior
    · exact value.property
    exact s.property _ _ _ prior⟩

open Std.DTreeMap.Internal (Impl)

private theorem map_lookup (t : Impl Nat (fun _ => Value)) (f : Value → Value) (i : Nat) :
    Impl.Const.get? (Impl.map (fun _ v => f v) t) i = (Impl.Const.get? t i).map f := by
  induction t with
  | leaf => rfl
  | inner n k v l r il ir =>
    simp only [Impl.Const.get?,Impl.map]
    cases compare i k <;> first | rfl | exact il | exact ir

theorem rename_row (t : Std.TreeMap Nat Value) (f : Value → Value) (i : Nat) :
    (t.map (fun _ v => f v))[i]? = t[i]?.map f := map_lookup _ _ _

def aliases (ps : Array Parameter) := ({} : Substitution).simplify ps

/-- Both naming walks can reuse a substitution and the proof that a
    supplied parameter batch generated it. Only the table is stored. -/
structure Aliases (cfg : CFG) where
  table : Substitution
  generated : ∃ ps : Parameters cfg, aliases ps.val = table

@[inline] def Parameters.simplify (ps : Parameters cfg) : Aliases cfg := ⟨aliases ps.val,ps,rfl⟩

def normalized (ps : Array Parameter) (v : Value) := (aliases ps).resolveParameter v

def Origins (cfg : CFG) (vs : Values) :=
  ∃ ps : Parameters cfg, ∀ pc i v, vs[pc]![i]? = some v → ∃ original, Named cfg pc i original ∧ normalized ps.val original = v

abbrev Renamed (cfg : CFG) := {vs : Values // Origins cfg vs}

@[inline] def Stored.rename (s : Stored cfg) (t : Aliases cfg) : Renamed cfg :=
  let ⟨a,generated⟩ := t
  if h : a.isEmpty then
    ⟨s.val,by
      obtain ⟨ps,eq⟩ := generated
      exact ⟨ps,fun pc i v hit => ⟨v,s.property pc i v hit,by simp [normalized,eq,Substitution.resolveParameter,h]⟩⟩⟩
  else
    ⟨s.val.map (fun row => row.map fun _ v => a.resolveParameter v),by
      obtain ⟨ps,eq⟩ := generated
      refine ⟨ps,fun pc i v hit => ?_⟩
      rw [row_lookup,Values.lookup,Array.getElem?_map] at hit
      cases at_ : s.val[pc]? <;> simp only [at_,Option.map_some,Option.bind_some,rename_row] at hit
      · contradiction
      rename_i row
      change (row.map (fun _ w => a.resolveParameter w))[i]? = some v at hit
      rw [rename_row] at hit
      obtain ⟨b,found,out⟩ := Option.map_eq_some'.mp hit
      exact ⟨b,s.property pc i b (by simpa [getElem!_def,at_] using found),by simpa [normalized,eq] using out⟩⟩

end Vive.Core.SSA.Builder
