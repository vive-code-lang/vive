-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.LoanValues
import Vive.Compiler.Correspondence.Homes

/-! A successful comparison of a field snapshot constrains its source
location. Its literal survives replacement of the comparison temporary.
Keep it only while the source itself is preserved. -/

namespace Vive.Compiler.Optimization.FieldWords
open Core Reference Correspondence.Frame

structure Fact where
  source : Borrows.Location
  value : UInt64
  deriving DecidableEq

instance : BEq Fact := instBEqOfDecidableEq

abbrev Facts := List Fact

def Holds (facts : Facts) (s : Slots) :=
  ∀ p ∈ facts, Loans.value s p.source = .ok (.word p.value)

def keep (preserved : Nat → Bool) (facts : Facts) := facts.filter (preserved ·.source.base)

theorem kept (known : Holds fs s) (same : ∀ i, preserved i = true → t[i]? = s[i]?) :
    Holds (keep preserved fs) t := by
  intro p hit
  obtain ⟨member,saved⟩ := List.mem_filter.mp hit
  simpa only [Loans.value,readPlace,readRoot,liveAt,same _ saved] using known p member

-- Save the compared location while its snapshot still names a live slot.
private def remember (loans : Thunk Loans.Facts) (words : Homes.Facts) (fs : Facts) (arg : Arg) : Facts :=
  match arg, Homes.original words arg with
  | .reg i, .lit n =>
    match Loans.get loans.get i false with
    | some loc => fs.insert ⟨loc,n⟩
    | none => fs
  | _,_ => fs

private theorem remembered (places : Loans.Holds loans.get s) (known : Homes.Holds words s)
    (prior : Holds fs s) : Holds (remember loans words fs a) s := by
  unfold remember
  split <;> try exact prior
  rename_i i n read
  split <;> try exact prior
  rename_i loc found
  intro x hit
  rcases List.mem_insert_iff.mp hit with rfl | old
  · obtain ⟨v,slot,place⟩ := Loans.find places found
    have h := Homes.original_value (a := .reg i) known
    simp only [read,Homes.meaning,slot,Bool.false_eq_true,↓reduceIte] at h
    exact place.trans h.symm
  · exact prior x old

def refineWords (eligible : Bool) (loans : Thunk Loans.Facts) (words : Homes.Facts) (fs : Facts) (op : Op) (ok : Bool) :=
  match op with
  | .cmp .eq a b =>
    if eligible && ok then remember loans words (remember loans words fs a) b else fs
  | _ => fs

theorem refined (places : Loans.Holds loans.get s) (raw : runOp policy s mem op = .ok out)
    (known : Homes.Holds words out.slots) (prior : Holds fs out.slots) :
    Holds (refineWords eligible loans words fs op out.ok) out.slots := by
  unfold refineWords
  split <;> try exact prior
  split <;> try exact prior
  obtain ⟨_,_,next⟩ := Result.bind_ok raw
  obtain ⟨_,_,hit⟩ := Result.bind_ok next
  cases hit
  exact remembered places known (remembered places known prior)

def rewrite (fields : Thunk Facts) (places : Thunk Loans.Facts) (op : Op) : Op :=
  match op with
  | .scalar d (.project i path) =>
    match fields.get.find? (fun f => decide (f.source = Loans.resolve places.get i path)) with
    | some f => .set d (.lit f.value)
    | none => op
  | _ => op

theorem rewritten (known : Holds fields.get s) (prior : Loans.Holds places.get s) :
    runOp policy s mem (rewrite fields places op) = runOp policy s mem op := by
  unfold rewrite
  split <;> try rfl
  rename_i d i path
  split <;> try rfl
  rename_i f hit
  have match_ := List.find?_some hit
  change decide (f.source = Loans.resolve places.get i path) = true at match_
  have value := known f (List.mem_of_find?_eq_some hit)
  rw [of_decide_eq_true match_, Loans.resolved prior] at value
  simp only [runOp,scalarResult,readArg,value,bind,Except.bind,pure,Except.pure]

end Vive.Compiler.Optimization.FieldWords
