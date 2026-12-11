-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Body
import Vive.Analysis.NameIndex

/-!
# A checked projection of C control labels

Some loop layouts contain several copies of the same scalar blocks.
Each copy has its own C label. A projection validates the *contents*
of every block and each of its jump targets after mapping labels,
including both continuations of a call. It can also put a negated
branch into its positive form by exchanging its two destinations.
The ordinary worker certificate operates on the projected graph.
-/
namespace Vive.C.Scalar.Control

def retarget (f : String → String) : Action → Action
  | .branch x l => .branch x (f l)
  | .overflow op x y dst l => .overflow op x y dst (f l)
  | a => a

def positive : Fragment → Fragment
  | ⟨ds,[.branch (.unary .logicalNot test) no],yes⟩ => ⟨ds,[.branch test yes],no⟩
  | other => other

def fragment (r : String → String) (f : Fragment) :=
  positive ⟨f.declarations, f.body.map (retarget r), r f.next⟩

/-- Identity mappings are used for workers that already have the ordinary labels. -/
inductive Layout where
  | plain
  | mapped (r : String → String)

def Layout.name : Layout → String → String
  | .plain => id
  | .mapped r => r

def Layout.call (m : Layout) (s : Invocation) :=
  {s with yes := m.name s.yes, no := m.name s.no}

def Layout.body (m : Layout) (b : Fragment) :=
  match m with
  | .plain => b
  | .mapped r => fragment r b

def Layout.block (m : Layout) : Block → Block
  | .call s => .call (m.call s)
  | .transfer b => .transfer (m.body b)
  | .ret flag => .ret flag

def Layout.exit (m : Layout) (e : Exit) := {e with label := m.name e.label}

structure Projection (m : Layout) (raw logical : Worker) : Prop where
  name : raw.name = logical.name
  params : raw.params = logical.params
  locals : raw.locals = logical.locals
  helpers : raw.helpers = logical.helpers
  entry : logical.entry = m.name raw.entry
  fetch : ∀ label, logical.fetch (m.name label) = (raw.fetch label).map m.block

structure Converted (raw : Worker) where
  worker : Worker
  layout : Layout
  valid : Projection layout raw worker

private theorem same (w : Worker) : Projection .plain w w := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro l
  change w.fetch l = (w.fetch l).map _
  cases w.fetch l with
  | none => rfl
  | some b => cases b <;> rfl

def canonical (label : String) := (label.splitOn "_lap_").head!

open Analysis (NameIndex)

private def index (w : Worker) : NameIndex (Option Block) :=
  let rows := NameIndex.first Prod.fst w.blocks
  ⟨fun label => (rows.get label).map Prod.snd⟩

private theorem index_get (w : Worker) : (index w).get = w.fetch := by
  funext label
  change (w.blocks.find? (·.1 == label)).map Prod.snd = w.blocks.lookup label
  induction w.blocks with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨name,block⟩ := row
    by_cases eq : name = label
    · simp [List.lookup_cons,eq]
    · simp [List.lookup_cons,eq,beq_eq_false_iff_ne.mpr (Ne.symm eq),ih]

/-- An absent target always maps to an absent target, even if its
    spelling happens to be another copy of a genuine logical label. -/
private def names (source : NameIndex (Option Block)) (label : String) :=
  if (source.get label).isSome then canonical label else ""

private def projected (w : Worker) (r : Layout) : Worker :=
  {w with entry := r.name w.entry, blocks := w.blocks.map fun (l,b) => (r.name l,r.block b)}

/-- A logical label may occur more than once only if all copies agree.
    Pass the prepared index to the scan so every block uses the same table. -/
private def consistent (target : NameIndex (Option Block)) (rows : List (String × Block)) :=
  decide (target.get "" = none ∧ ∀ p ∈ rows, target.get p.1 = some p.2)

def choose (w : Worker) : Converted w := Id.run do
  let direct : Converted w := ⟨w,.plain,same w⟩
  if !w.blocks.any (fun p => p.1.contains '_') then return direct
  let source := index w
  let r := Layout.mapped (names source)
  let t := projected w r
  if h : consistent (index t) t.blocks then
    have fetch : ∀ label, t.fetch (r.name label) = (w.fetch label).map r.block := by
      simp only [consistent,decide_eq_true_eq,index_get] at h
      intro label
      cases found : w.fetch label with
      | none => simpa [r,Layout.name,names,source,index_get,found] using h.1
      | some b =>
        obtain ⟨before,after,rows,_⟩ := List.lookup_eq_some_iff.mp found
        have hit : (label,b) ∈ w.blocks := by simp [rows]
        exact h.2 _ (List.mem_map_of_mem hit)
    return ⟨t,r,rfl,rfl,rfl,rfl,rfl,fetch⟩
  else return direct

def normalized (w : Worker) := (choose w).worker
def mapping (w : Worker) := (choose w).layout

theorem valid (w : Worker) : Projection (mapping w) w (normalized w) := (choose w).valid

end Vive.C.Scalar.Control
