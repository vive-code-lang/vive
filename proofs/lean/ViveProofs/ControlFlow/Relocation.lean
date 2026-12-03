-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ControlFlow.Placement

/-! Relocation closes all links left by product placement. Each link
    resolves in the final array, including the trailing fallthrough
    of a run inserted on an edge. -/
namespace ViveProofs.ControlFlow.Placement

open Vive.Core Check.PlaceOperands

private theorem Address.resolve (addr : Address n size target) (map : Starts starts n size) :
    target.resolve starts < size := by
  cases target with
  | original _ => exact map.get addr
  | inserted _ => exact addr

private theorem size_patch (starts : Array Nat) (ops : Array Instr) (link : Link) :
    (patch starts ops link).size = ops.size := by
  obtain ⟨i,a,c⟩ := link
  unfold patch
  dsimp only
  split <;> simp [Array.set!]

private theorem untouched (starts : Array Nat) (ops : Array Instr) (link : Link) (different : link.1 ≠ pc) :
    (patch starts ops link)[pc]? = ops[pc]? := by
  obtain ⟨i,a,c⟩ := link
  change i ≠ pc at different
  unfold patch
  dsimp only
  split <;> simp [Array.set!,Array.getElem?_setIfInBounds,different]

private theorem repaired (ops : Array Instr) (link : Link) (ok : LinkFits n ops.size link)
    (map : Starts starts n ops.size) (hit : (patch starts ops link)[link.1]? = some op) : Within ops.size op := by
  obtain ⟨i,a,c⟩ := link
  obtain ⟨bound,left,right⟩ := ok
  change i < ops.size at bound
  have x : a.resolve starts < ops.size := left.resolve map
  have y : c.resolve starts < ops.size := right.resolve map
  unfold patch at hit
  dsimp only at hit
  rw [getElem!_pos ops i bound] at hit
  cases eq : ops[i] <;> simp [Array.set!,bound,eq] at hit <;> subst op <;> simp [Within,x,y]

/-- An unresolved target has a pending patch at its instruction. -/
private def Pending (ops : Array Instr) (links : List Link) :=
  ∀ (i : Nat) ins, ops[i]? = some ins → Within ops.size ins ∨ i ∈ links.map Prod.fst

private theorem pending (layout : Layout n n b starts) (nonempty : 0 < n) : Pending b.ops b.links := by
  intro i ins atPC
  have width := layout.starts.count
  by_cases final : i+1 = b.ops.size
  · exact (layout.ends nonempty i ins atPC final).imp_left (fun fit => fit.le width)
  have inside := (Array.getElem?_eq_some_iff.mp atPC).1
  exact .inl ((layout.built.raw _ _ atPC).le (by omega))

private theorem Pending.patch (next : Pending ops (link :: rest)) (valid : LinkFits n ops.size link)
    (map : Starts starts n ops.size) : Pending (patch starts ops link) rest := by
  intro i op hit
  rw [size_patch]
  by_cases here : link.1 = i
  · subst i
    exact .inl (repaired ops link valid map hit)
  rw [untouched starts ops link here] at hit
  simpa [Ne.symm here] using next i op hit

private theorem install (links : List Link) (next : Pending ops links) (init : 0 < ops.size)
    (valid : ∀ x ∈ links, LinkFits n ops.size x) (map : Starts starts n ops.size) :
    Graph (links.foldl (patch starts) ops) := by
  induction links generalizing ops with
  | nil =>
    refine ⟨init,?_⟩
    intro ins member
    obtain ⟨i,atPC⟩ := Array.mem_iff_getElem?.mp member
    exact (next i ins atPC).resolve_right (by simp)
  | cons link rest ih =>
    obtain ⟨here,remaining⟩ := List.forall_mem_cons.mp valid
    exact ih (next.patch here map) (by rwa [size_patch]) (by rwa [size_patch]) (by rwa [size_patch])

theorem lowered (input : Graph code) : Graph (lower plan scope d code).2 := by
  unfold lower
  split
  · exact input
  have layout := assembled (plan := plan) (scope := scope) (d := d) input
  exact install _ (pending layout input.entry) (Nat.lt_of_lt_of_le input.entry layout.starts.count) layout.built.links layout.starts

private theorem patch_all_size (starts : Array Nat) (ops : Array Instr) (links : List Link) :
    (links.foldl (patch starts) ops).size = ops.size := by
  induction links generalizing ops with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,ih,size_patch]

theorem aligned (input : Aligned d code) :
    let out := lower plan scope d code
    Aligned out.1 out.2 := by
  have shape := lowered (plan := plan) (scope := scope) (d := d) input.toGraph
  unfold lower at shape ⊢
  by_cases skip : plan.products.isEmpty
  · simpa only [if_pos skip]
  simp only [if_neg skip] at shape ⊢
  let a := assemble plan scope d code
  have layout := assembled (plan := plan) (scope := scope) (d := d) input.toGraph
  have width : a.1.lines.size = (a.1.links.foldl (patch a.2) a.1.ops).size :=
    layout.built.width.trans (patch_all_size ..).symm
  refine ⟨shape,width,⟨?_,?_⟩⟩
  · exact width.symm ▸ shape.entry
  intro point h
  obtain ⟨⟨name,i⟩,prior,rfl⟩ := List.mem_map.mp h
  have fit : i < code.size := input.width ▸ input.labelled.labels (name,i) prior
  exact layout.built.width.symm ▸ layout.starts.get fit

end ViveProofs.ControlFlow.Placement
