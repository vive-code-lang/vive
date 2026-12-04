-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Dynamic.Symbol

/-! Reconstruct symbolic bindings across the indexed straight-line paths. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
def Rail (cfg : CFG) (i first pc : Nat) :=
  first ≤ pc ∧ ∀ k, first ≤ k → k < pc →
    cfg.predecessors[k+1]! = [.from k .success] ∧ (i < cfg.entry.size → Keeps i cfg.effects[k]!.success)

theorem rail (h : Passage cfg i first pc) : Rail cfg i first pc :=
  ⟨h.1,fun k a b => ⟨(h.2 k a b).1,fun _ => (h.2 k a b).2⟩⟩

structure Layout (cfg : CFG) extends Indexed cfg where
  chain : ∀ pc < cfg.heads.size, cfg.heads[pc]! ≤ pc ∧
    ∀ k, cfg.heads[pc]! ≤ k → k < pc → cfg.predecessors[k+1]! = [.from k .success]
  width : cfg.writes.size = cfg.entry.size

private theorem columns_size (entry : Array Bool) (code : Array Vive.Core.Instr) (effects preds) :
    (CFG.index entry code effects preds).writes.size = entry.size := by
  have eq := congrArg MProd.snd (index_eq entry code effects preds)
  change (CFG.index entry code effects preds).writes = _ at eq
  rw [eq]
  exact List.foldlRecOn (motive:=fun s : Group => s.2.size = entry.size) _ _
    (by simp [init]) (fun _ h _ _ => (grow_width _).trans h)

theorem Layout.index (entry : Array Bool) (code : Array Vive.Core.Instr) (preds effects) :
    Layout (CFG.index entry code effects preds) := by
  refine ⟨layout _ _ _ _,?_,columns_size _ _ _ _⟩
  intro pc hi
  have segs := heads entry code preds effects
  obtain ⟨le,go⟩ := segs.2 pc (segs.1 ▸ hi)
  exact ⟨le,fun _ a b => (inline_before (go _ a b)).2⟩

theorem constructed (d : Proc) (code : Array Vive.Core.Instr) (calls keep) :
    Layout (configuration d code calls keep) := Layout.index _ _ _ _

theorem Layout.missed (h : Layout cfg) (hi : pc < cfg.heads.size) (miss : cfg.previous pc i = none) :
    Rail cfg i cfg.heads[pc]! pc := by
  obtain ⟨le,links⟩ := h.chain pc hi
  refine ⟨le,fun k lo lt => ⟨links k lo lt,?_⟩⟩
  intro inside
  have loc := h.previous pc hi i inside
  rw [miss] at loc
  exact (loc.2 k lo lt).2

theorem Layout.hit (h : Layout cfg) (hi : pc < cfg.heads.size) (found : cfg.previous pc i = some (k,d)) :
    Located cfg pc i (some (k,d)) := by
  by_cases bound : i < cfg.entry.size
  · rw [←found]; exact h.previous pc hi i bound
  have empty : cfg.writes[i]! = #[] := getElem!_neg _ _ (h.width ▸ bound)
  have no : cfg.previous pc i = none := by
    unfold CFG.previous
    dsimp only
    split <;> try rfl
    rw [CFG.localWrite?,empty,latest _ (by intro _ _ _ bad; simp at bad)]
    rfl
  rw [no] at found; contradiction

theorem single {path : Routes cfg} (one : cfg.predecessors[pc]! = [edge]) (sent : Sends path edge i key) :
    Names path pc i key := by
  refine .common (fun _ => key) ?_ (fun _ _ => .inr rfl)
  intro e et
  have mem := path.listed et
  rw [one] at mem
  rwa [List.mem_singleton.mp mem]

theorem bypass {path : Routes cfg} (via : Direct cfg.predecessors cfg.effects pc edge) (sent : Sends path edge i key) :
    Names path pc i key := by
  induction via with
  | atEdge only_ => exact single only_ sent
  | @skip pc prev e side one yes no earlier ih =>
    refine single one (.keep (fun _ => ?_) (ih sent))
    cases side <;> simp [changes,yes,no]

theorem Rail.forward {path : Routes cfg} (via : Rail cfg i k pc) (origin : Names path k i key) :
    Names path pc i key := by
  induction pc with
  | zero => cases Nat.eq_zero_of_le_zero via.1; exact origin
  | succ pc ih =>
    by_cases eq : k = pc+1
    · rwa [eq] at origin
    have le : k ≤ pc := by have := via.1; omega
    obtain ⟨one,kept⟩ := via.2 pc le (by omega)
    exact single one (.keep kept (ih ⟨le,fun x lo hi => via.2 x lo (by omega)⟩))

theorem located_send {path : Routes cfg} (h : Located cfg pc i (some (k,d))) (sent : Sends path (.from k .success) i key) :
    Names path pc i key := (rail h.2.2).forward (single h.2.1 sent)

end ViveProofs.Optimization.Naming.Dynamic
