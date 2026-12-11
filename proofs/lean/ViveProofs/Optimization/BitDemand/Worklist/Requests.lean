-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand
import ViveProofs.Optimization.BitDemand.Bits
import ViveProofs.Optimization.WordFacts.Replay

namespace ViveProofs.Optimization.BitDemand.Worklist
open Vive.Core SSA
open SSA.WordFacts (Context Cache known wordFacts compare?)
open Vive.Core.BitDemand (Mask Demand propagate)

open WordFacts (Replays wordFacts_replays)
open Vive.Core.BitDemand (operandFacts operands)

abbrev Request := SSA.Value × Mask

def value (w : Word) (m : Mask) : List Request := match w with
  | .use src => [(src,m)]
  | _ => []

def binding (b : Binding) (m : Mask) : List Request := match b with
  | .value _ (some src) .. => [(src,m)]
  | _ => []

/-- Incoming bits needed for an instruction result, including both
sides of an unresolved selection. -/
def needs (c : Context) (need : Mask) : Operation Binding Word → StateM Cache (List Request)
  | .scalar _ (.project src ⟨true,[]⟩) | .borrow _ src ⟨false,[]⟩ => pure (binding src need)
  | .set _ w => pure (value w need)
  | .select cmp _ a b x y => do
    let pick := compare? cmp (← wordFacts c a) (← wordFacts c b)
    let used := match pick with
      | some yes => value (if yes then x else y) need
      | none => value x need ++ value y need
    return value a all ++ value b all ++ used
  | .bin f _ a b => do
    let (ma,mb) ← operands (operandFacts c) f a b need
    return value a ma ++ value b mb
  | _ => pure []

def requests (c : Context) (v : SSA.Value) (need : Mask) : StateM Cache (List Request) := match v with
  | .param .. => pure (((c.params[v]?.map (·.inputs)).getD []).map (·,need))
  | .result pc _ true => match c.p.graph.sites[pc]!.instruction with
    | .step op .. => needs c need op
    | _ => pure []
  | _ => pure []

theorem operands_replay (c : Context) (f : Bin) (a b : Word) (need : Mask) :
    Replays (operands (operandFacts c) f a b need) := by
  have replay (dst src) : Replays (operandFacts c dst src) := by
    unfold operandFacts
    repeat' first | exact wordFacts_replays _ _ | exact .pure_ | split
  unfold operands
  cases f <;> repeat first | exact .pure_ | apply (replay _ _).next_; intro _

theorem needs_replay (c : Context) (need : Mask) (op : Operation Binding Word) :
    Replays (needs c need op) := by
  unfold needs
  split <;> repeat first
    | exact .pure_
    | apply (wordFacts_replays _ _).next_; intro _
    | apply (operands_replay _ _ _ _ _).next_; rintro ⟨_,_⟩

theorem requests_replay (c : Context) (v : SSA.Value) (need : Mask) :
    Replays (requests c v need) := by
  unfold requests
  repeat' first | exact .pure_ | exact needs_replay _ _ _ | split

def perform (d : Demand) (rs : List Request) := rs.foldl (fun d r => d.add r.1 r.2) d

@[simp] theorem perform_nil : perform d [] = d := rfl
@[simp] theorem perform_cons : perform d (r :: rs) = perform (d.add r.1 r.2) rs := rfl
theorem perform_append (d : Demand) (as bs : List Request) : perform d (as ++ bs) = perform (perform d as) bs :=
  List.foldl_append

theorem perform_value (w : Word) : perform d (value w m) = d.word w m := by cases w <;> rfl
theorem perform_binding (b : Binding) : perform d (binding b m) = d.input b m := by cases b with
  | value _ x => cases x <;> rfl
  | place => rfl

def mask (d : Demand) (v : SSA.Value) : Mask := d.masks.getD v 0

private theorem get (d : Demand) (v : SSA.Value) : d.masks.get! v = mask d v := by
  exact Std.HashMap.getElem!_eq_getD_default

/-- One actual worklist step issues the specified requests in order
and carries the same cache into the next step. -/
theorem propagate_eq (c : Context) (v : SSA.Value) (d : Demand) (s : Cache) :
    propagate c v d s = let r := requests c v (mask d v) s; (perform d r.1,r.2) := by
  cases v with
  | param pc slot =>
    simp only [propagate,requests,get]
    cases c.params[SSA.Value.param pc slot]? <;> simp [perform,List.foldl_map,pure,StateT.pure]
  | result pc slot ok =>
    cases ok
    · rfl
    simp only [propagate,requests,get]
    cases c.p.graph.sites[pc]!.instruction with
    | step op i j =>
      fun_cases needs c (mask d (.result pc slot true)) op <;> simp_all only [needs,pure,StateT.pure,bind,StateT.bind,perform_nil,perform_value,perform_binding,perform_append]
      all_goals repeat' first | rfl | simp_all only [StateT.pure,perform_append,perform_value] | split
    | _ => rfl
  | _ => rfl

end ViveProofs.Optimization.BitDemand.Worklist
