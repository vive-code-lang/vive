-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Emission.Form

/-! An arm retains its authored pattern and arrow. An inline value
    returns from the procedure. An assignment, transfer, explicit
    invocation or guard keeps its statement meaning. -/
namespace ViveProofs.Parser.Layout.Emission
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout.Line (caseHead caseBody transfers word)
open Vive.Surface.Frame.Logical.Conditional (arms)

def pattern (ts : Array Token) (i : Nat) :=
  ts[0]!.toSite.token "case" :: (ts.extract 0 (i+1)).toList

def body (ts : Array Token) (i : Nat) := ts.extract (i+1) ts.size

abbrev ArmStatement (args : Array Token) :=
  args[0]!.text ∈ transfers ∨ Has args 1 "=" ∨ Command args 0 args.size

def returns (args : Array Token) :=
  if ArmStatement args then [] else [args[0]!.toSite.token "return"]

def wrap (ts : Array Token) (i : Nat) (payload : List Token) :=
  pattern ts i ++ [ts[0]!.toSite.token "{"] ++ payload ++ [ts.back!.toSite.token "}"]

def MatchArm (ts : Array Token) (i : Nat) (out : Array Token) :=
  let args := body ts i
  if args[0]!.text = "if" then
    ∃ xs, Conditional.Arms args #[ts[0]!.toSite.token "return"] xs ∧ out.toList = wrap ts i xs.toList
  else out.toList = wrap ts i (returns args ++ args.toList ++ [ts.back!.toSite.token ";"])

theorem caseHead_eq : (caseHead ts i).toList = pattern ts i := by simp [caseHead,pattern]

private theorem placed (ts : Array Token) (i : Nat) (body : Array Token) :
    (((caseHead ts i).push (ts[0]!.toSite.token "{") ++ body).push (ts.back!.toSite.token "}")).toList =
      wrap ts i body.toList := by simp [wrap,caseHead_eq]

theorem caseBody_iff : caseBody path ts i = .ok out ↔ MatchArm ts i out := by
  unfold caseBody MatchArm
  simp only [body,beq_iff_eq]
  split
  · simp only [←Conditional.arms_iff (path:=path)]
    cases h : arms path (ts.extract (i+1) ts.size) #[ts[0]!.toSite.token "return"] with
    | error e => simp [bind,Except.bind]
    | ok xs =>
      simp only [bind,Except.bind,pure,Except.pure,Except.ok.injEq,exists_eq_left']
      rw [←Array.toList_inj,placed]
      exact eq_comm
  · simp only [pure_bind,pure,Except.pure,bind,Except.bind]
    let a := ts.extract (i+1) ts.size
    have cond : (!(transfers.contains a[0]!.text || word a 1 "=" ||
        Frame.Logical.Layout.invocationOrGuard a 0 a.size)) ↔ ¬ArmStatement a := by
      simp [ArmStatement,←word_iff,←command_iff,and_assoc]
    unfold a at cond
    simp only [returns,cond]
    by_cases explicit_ : ArmStatement (ts.extract (i+1) ts.size) <;>
      simp only [explicit_,not_true_eq_false,not_false_eq_true,↓reduceIte,Except.ok.injEq] <;>
      rw [←Array.toList_inj] <;> simp [wrap,caseHead_eq,eq_comm]

theorem pattern_sites (src : Sites p ts.toList) (ne : 0 < ts.size) : Sites p (pattern ts i) := by
  exact Sites.cons.mpr ⟨src.item ne,src.extract _ _⟩

private theorem wrap_sites (src : Sites p ts.toList) (ne : 0 < ts.size) (payload : Sites p xs) : Sites p (wrap ts i xs) := by
  simp only [wrap,Sites.append,Sites.cons,Sites.nil,Sites.stamp,and_true]
  exact ⟨⟨⟨pattern_sites src ne,src.item ne⟩,payload⟩,src.last ne⟩

theorem MatchArm.sites (arm : MatchArm ts i out) (inside : i+1 < ts.size) (src : Sites p ts.toList) : Sites p out.toList := by
  have ne : 0 < ts.size := by omega
  have inputs : Sites p (body ts i).toList := src.extract _ _
  have first := src.item ne
  have last := src.last ne
  unfold MatchArm at arm
  dsimp only at arm
  split at arm
  · obtain ⟨xs,cond,eq⟩ := arm
    rw [eq]
    exact wrap_sites src ne (cond.sites inputs (by simp [first]))
  · rw [arm]
    apply wrap_sites src ne
    have front : p (body ts i)[0]!.toSite := inputs.item (by simp [body]; omega)
    unfold returns
    split <;> simp [inputs,front,last]

end ViveProofs.Parser.Layout.Emission
