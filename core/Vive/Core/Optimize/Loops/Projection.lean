-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Bounds

namespace Vive.Core.Loops

/-- A guarded traversal numbers its entry zero and retains the original PCs of
    all the other instructions. Leaving this set resumes the checked graph. -/
structure Projection where
  private mk ::
  first : Nat
  pcs : Array Nat
  private positions : Std.HashMap Nat Nat
  private indexed : ∀ (pc i : Nat), positions[pc]? = some i → pcs[i]? = some pc
  private entry : positions[first]? = some 0

private structure Index where
  pcs : Array Nat := #[]
  positions : Std.HashMap Nat Nat := {}
  indexed : ∀ (pc i : Nat), positions[pc]? = some i → pcs[i]? = some pc := by simp

private def Index.insert (xs : Index) (pc : Nat) : Index :=
  if xs.positions.contains pc then xs else
  { pcs := xs.pcs.push pc
    positions := xs.positions.insert pc xs.pcs.size
    indexed := by
      intro k i found
      by_cases same : pc = k
      · subst k
        simp at found
        subst i
        simp
      · have old : xs.positions[k]? = some i := by simpa [Std.HashMap.getElem?_insert, same] using found
        have atPC := xs.indexed k i old
        have inside := (Array.getElem?_eq_some_iff.mp atPC).1
        simpa [Array.getElem?_push, inside, Nat.ne_of_lt inside] using atPC }

def Projection.ofPCs (first : Nat) (members : Array Nat) : Option { r : Projection // r.first = first } := do
  let index := members.foldl Index.insert (({} : Index).insert first)
  if h : index.positions[first]? = some 0 then return ⟨⟨first,index.pcs,index.positions,index.indexed,h⟩,rfl⟩
  none

@[inline] def Projection.position? (r : Projection) (pc : Nat) := r.positions[pc]?
@[inline] def Projection.contains (r : Projection) (pc : Nat) := r.positions.contains pc

def Projection.graph (r : Projection) (source : Analysis.Bounds.Graph) : Analysis.Bounds.Graph :=
  r.pcs.map fun pc => (source[pc]?.getD []).filterMap fun (dst,effect) =>
    (r.position? dst).map (·, effect)

theorem Projection.project (r : Projection) (fromPC : r.position? pc = some i)
    (toPC : r.position? dst = some j) (step : Analysis.Bounds.Step g pc x dst y) :
    Analysis.Bounds.Step (r.graph g) i x j y := by
  obtain ⟨effect,member,taken⟩ := step
  refine ⟨effect,?_,taken⟩
  have original := r.indexed pc i fromPC
  simpa [Projection.graph, Array.getElem?_map, original] using
    (List.mem_filterMap.mpr ⟨(dst,effect),member,by simp [toPC]⟩ :
      (j,effect) ∈ (g[pc]?.getD []).filterMap (fun (d,e) => (r.position? d).map (·,e)))

/-- A version's entry assumptions hold only until execution leaves that copy. -/
inductive Projection.Path (r : Projection) (g : Analysis.Bounds.Graph) (initial : System.State) :
    Nat → System.State → Prop where
  | enter : Path r g initial r.first initial
  | next : Path r g initial pc x → r.position? dst = some j →
      Analysis.Bounds.Step g pc x dst y → Path r g initial dst y

theorem Projection.Path.visit (path : Projection.Path r g initial pc x) :
    ∃ i, r.position? pc = some i ∧ Analysis.Visit (Analysis.Bounds.Step (r.graph g)) initial i x := by
  induction path with
  | enter => exact ⟨0,r.entry,.entry⟩
  | next _ dest step ih =>
    obtain ⟨i,src,visit⟩ := ih
    exact ⟨_,dest,.next visit (r.project src dest step)⟩

/-- Guarded entries and internal copies keep the original PC as their label
    within the chosen label space. -/
def Projection.target (r : Projection) (header size : Nat) (gate hot : Bool) (pc dst : Nat) :=
  let space := if hot then (if dst == header || r.contains dst then 1 else 0)
               else if dst == header && pc != header && !r.contains pc then (if gate then 2 else 1) else 0
  space * size + dst

end Vive.Core.Loops
