-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Copies.Projection

namespace ViveProofs.Scheduling.Copies
open Vive.Core Reference

/-- A blueprint for the calls in each copy, indexed by their
    original instruction positions. Ordinary worker metadata and
    the SSA operands come directly from the selected declaration. -/
structure Table where
  labels : List String
  origin : String → String
  target : String → Nat → String → String

namespace Table
variable (b : Table)

private def site (f : String → String) (s : SSA.Site) := {s with instruction := redirect f s.instruction}

private theorem lowered (f : String → String) (s : SSA.Site) : (site f s).lower = redirect f s.lower := by
  unfold SSA.Site.lower site
  dsimp only
  cases s.instruction <;> try rfl
  case step op y n => cases op <;> first | rfl | (rename_i op; cases op <;> rfl)

def copy (name : String) (q : CheckedProc) : CheckedProc :=
  let g := q.graph
  let sites := g.sites.mapIdx (fun i => site (b.target name i))
  {q with decl := {q.decl with name}, graph := SSA.Graph.ofSites sites g.heads g.parameters g.values g.calls g.fixedInputs}

theorem copied (key : String) (q : CheckedProc) (pc : Nat) :
    (b.copy key q).code[pc]? = q.code[pc]?.map (redirect (b.target key pc)) := by
  simp only [copy,CheckedProc.code,SSA.Graph.frame_eq]
  change ((q.graph.sites.mapIdx (fun i => site (b.target key i))).map SSA.Site.lower)[pc]? = _
  rw [Array.getElem?_map,Array.getElem?_mapIdx,Array.getElem?_map]
  cases q.graph.sites[pc]? <;> simp [lowered]

def graph (p : Checked) := {p with procs := b.labels.filterMap fun key => (p.findProc? (b.origin key)).map (b.copy key)}

def proc (p : Checked) (q : CheckedProc) :=
  let n := b.origin q.decl.name
  {(p.findProc? n).getD q with decl := {q.decl with name := n}}

private theorem symbol {p : Checked} (here : p.findProc? n = some q) : q.decl.name = n := by
  rw [Checked.findProc?_eq] at here
  simpa using List.find?_some here

theorem restored (here : p.findProc? (b.origin k) = some q) : b.proc p (b.copy k q) = q := by
  simp only [proc,copy,here,Option.getD_some]
  rw [←symbol here]

theorem included (mem : q ∈ (b.graph p).procs) :
    ∃ key ∈ b.labels, ∃ w, p.findProc? (b.origin key) = some w ∧ q = b.copy key w := by
  obtain ⟨k,m,found⟩ := List.mem_filterMap.mp mem
  obtain ⟨w,h,rfl⟩ := Option.map_eq_some.mp found
  exact ⟨k,m,w,h,rfl⟩

theorem find (hit : (b.graph p).findProc? key = some q) : p.findProc? (b.origin key) = some (b.proc p q) := by
  rw [←symbol hit]
  rw [Checked.findProc?_eq] at hit
  obtain ⟨k,_,w,orig,rfl⟩ := b.included (List.mem_of_find?_eq_some hit)
  rw [restored b orig]
  exact orig

def resolved (key : String) (i : Nat) : Instr → Prop
  | .step (.call n ..) .. => b.origin (b.target key i n) = n
  | _ => True

instance : Decidable (b.resolved k i ins) := by unfold resolved; split <;> infer_instance

private theorem recovered (ok : b.resolved k i ins) : redirect b.origin (redirect (b.target k i) ins) = ins := by
  cases ins <;> try rfl
  case step op y n =>
    cases op <;> try rfl
    unfold resolved at ok
    simp [redirect,ok]

def valid (p : Checked) := ∀ key ∈ b.labels, ∀ w ∈ (p.findProc? (b.origin key)).toList,
  ∀ i : Fin w.code.size, b.resolved key i.val w.code[i.val]

instance : Decidable (b.valid p) := by unfold valid; infer_instance

theorem code (ok : b.valid p) (mem : q ∈ (b.graph p).procs) (pc : Nat) :
    (b.proc p q).code[pc]? = q.code[pc]?.map (redirect b.origin) := by
  obtain ⟨k,hit,w,orig,rfl⟩ := b.included mem
  rw [restored b orig,copied]
  cases ins : w.code[pc]? with
  | none => rfl
  | some i =>
    obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp ins
    exact congrArg some (b.recovered (ok k hit w (by rw [orig]; simp) ⟨pc,lt⟩)).symm

def projection (b : Table) (ok : b.valid p) : Projection (b.graph p) p where
  name := b.origin
  proc := b.proc p
  find := b.find
  header := fun _ => rfl
  code := fun _ h => b.code ok h

end Table

end ViveProofs.Scheduling.Copies
