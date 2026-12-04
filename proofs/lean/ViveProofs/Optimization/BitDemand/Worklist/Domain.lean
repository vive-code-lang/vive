-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Worklist.Requests

namespace ViveProofs.Optimization.BitDemand.Worklist
open Vive.Core SSA
open SSA.WordFacts (Context Cache known wordFacts compare?)
open Vive.Core.BitDemand (Mask Demand propagate)

noncomputable section

/-- Every source that could receive a propagation request, including
a binding reached by reference projection and the compact inputs of
a join. This list is used only in the finiteness argument. -/
private def basis (op : Operation Binding Word) :=
  op.foldOperands [] (fun xs _ b => b.input?.getD .vacant :: xs) (fun xs w => w.value?.getD .vacant :: xs)

private def sources (site : SSA.Site) := match site.instruction with
  | .step op .. => basis op
  | _ => []

def domain (c : Context) :=
  c.params.toList.flatMap (fun kv => kv.2.inputs) ++ (default :: c.p.graph.sites.toList).flatMap sources

private theorem included {c : Context} {pc : Nat} (at_ : c.p.graph.sites[pc]!.instruction = .step op y n)
    (read : v ∈ basis op) : v ∈ domain c := by
  have site : c.p.graph.sites[pc]! ∈ default :: c.p.graph.sites.toList := by
    rw [getElem!_def]
    cases h : c.p.graph.sites[pc]? with
    | some s => exact .tail _ (Array.mem_toList.mpr (Array.mem_of_getElem? h))
    | none => exact .head _
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,site,by simpa [sources,at_]⟩)

def Inside (vs : List SSA.Value) (rs : List Request) := ∀ r ∈ rs, r.1 ∈ vs

private theorem Inside.nil : Inside vs [] := by simp [Inside]
private theorem Inside.append (a : Inside vs rs) (b : Inside vs ts) : Inside vs (rs ++ ts) :=
  List.forall_mem_append.mpr ⟨a,b⟩

private theorem Inside.val (h : w.value?.getD .vacant ∈ vs) : Inside vs (value w m) := by
  cases w <;> simp [Inside,value] <;> exact h

private theorem Inside.src (h : b.input?.getD .vacant ∈ vs) : Inside vs (binding b m) := by
  unfold binding
  split <;> simp [Inside] <;> exact h

private theorem bounded (op : Operation Binding Word) : Inside (basis op) (needs c m op s).1 := by
  unfold needs
  split <;> simp only [pure,StateT.pure,bind,StateT.bind]
  all_goals repeat' first
    | exact Inside.nil
    | apply Inside.append
    | split
    | apply Inside.val
    | apply Inside.src
    | exact List.Mem.head _
    | apply List.Mem.tail

theorem finite (c : Context) (v : SSA.Value) (m : Mask) (s : Cache) : Inside (domain c) (requests c v m s).1 := by
  unfold requests
  split
  · rename_i pc slot
    cases h : c.params[SSA.Value.param pc slot]? with
    | none => exact Inside.nil
    | some p =>
      intro r mem
      obtain ⟨src,srcIn,rfl⟩ := List.mem_map.mp mem
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨(_,p),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h,srcIn⟩)
  · rename_i pc slot
    cases hit : c.p.graph.sites[pc]!.instruction with
    | step op i j => exact fun r mem => included hit (bounded op r mem)
    | _ => exact Inside.nil
  · exact Inside.nil

end

end ViveProofs.Optimization.BitDemand.Worklist
