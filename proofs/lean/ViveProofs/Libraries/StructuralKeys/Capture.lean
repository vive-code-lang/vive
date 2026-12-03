-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.StructuralKeys.Reader
import ViveProofs.Surface.Frontend

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

open Vive.Compiler.Correspondence

abbrev Request := Kind × Ty

def Sound (rs : List Record) (p : Checked) (recipe : Selection.Recipe) (req : Request) :=
  ∀ q, p.findProc? (recipe.name req.1 req.2) = some q → Nonempty (Witness rs p q req.1 req.2)

private def one (rs : List Record) (p : Checked) (recipe : Selection.Recipe) (req : Request) :
    Result (PLift (Sound rs p recipe req)) :=
  match found : p.findProc? (recipe.name req.1 req.2) with
  | none => .ok ⟨fun _ h => by cases h.symm.trans found⟩
  | some worker => do
    let w ← inspect rs p worker req.1 req.2
    return ⟨fun _ h => (Option.some.inj (found.symm.trans h)) ▸ ⟨w⟩⟩

private def each (rs : List Record) (p : Checked) (recipe : Selection.Recipe) :
    (xs : List Request) → Result (PLift (∀ r ∈ xs, Sound rs p recipe r))
  | [] => .ok ⟨by simp⟩
  | k::ks => do
    let h ← one rs p recipe k
    let t ← each rs p recipe ks
    return ⟨by
      intro r e
      rcases List.mem_cons.mp e with rfl|more
      · exact h.down
      · exact t.down _ more⟩

section
variable {src : Selection.Inputs} {linked graph : Checked} {named : Selection.Names} {root : String}

abbrev Covered (v : Selection.Validation src linked graph named root) :=
  ∀ r ∈ v.keys.requests, Sound src.records graph v.keys r

def check (v : Selection.Validation src linked graph named root) : Result (PLift (Covered v)) :=
  each src.records graph v.keys v.keys.requests

private theorem sequence_fetch (s : Selection.Sequence code pc last pre) : ∃ i : Nat, code[i]? = some last := by
  induction pre generalizing pc with
  | nil => exact ⟨pc,s⟩
  | cons _ _ ih => exact ih s.2

variable {v : Selection.Validation src linked graph named root}

/-- At any visited site with a worker expansion, the source operands
    identify a real callee in the selected graph and its content contract.
    Unused recipe requests may have been removed by reachability pruning. -/
theorem Covered.invoked (coverage : Covered v) (name : symbol ∈ v.forward.names)
    (found : v.meaning.findProc? symbol = some caller) (original : Selection.Original v.context inst raw caller)
    (inside : pc < raw.code.size) (reached : Alignment.Live caller.code pc)
    (use : Selection.plan inst raw pc raw.code[pc]! = .worker op ty pre args y z) :
    let key := v.keys.name op ty
    Selection.Sequence caller.code pc (.step (.call key [] args []) y z) pre ∧
      ∃ issued, graph.findProc? key = some issued ∧ Nonempty (Witness src.records graph issued op ty) := by
  have matched := original.faithful.2.2.2 pc (List.mem_range.mpr inside)
  obtain ⟨action,read_,body⟩ := matched.visited reached
  unfold Selection.Context.expansion Selection.action at read_
  rw [use] at read_
  obtain ⟨member,_,rfl⟩ := Selection.Recipe.invoked read_
  refine ⟨body,?_⟩
  obtain ⟨_,_,src_,_,align⟩ := v.forward.lookup _ name
  cases Option.some.inj (src_.symm.trans found)
  obtain ⟨_,fetch⟩ := sequence_fetch body
  obtain ⟨_,q,_,target,_⟩ := v.forward.lookup _ (align.calls fetch)
  exact ⟨q,target,coverage (op,ty) member q target⟩

end

structure Certificate (files : Vive.Source.Files) (root : String) where
  source : Surface.Translation files root
  covered : Covered source.selected.selection

abbrev Certificate.recipe (c : Certificate files root) := c.source.selected.selection.keys
abbrev Certificate.graph (c : Certificate files root) := c.source.selected.graph

/-- The generated key workers present in the actual specialization. -/
def Certificate.requests (c : Certificate files root) : List Request :=
  c.recipe.requests.filter fun r => (c.graph.findProc? (c.recipe.name r.1 r.2)).isSome

theorem Certificate.worker (c : Certificate files root) (member : (op,ty) ∈ c.requests) :
    ∃ q, c.graph.findProc? (c.recipe.name op ty) = some q ∧ Nonempty (Witness c.source.input.records c.graph q op ty) := by
  obtain ⟨hit,present⟩ := List.mem_filter.mp member
  obtain ⟨q,found⟩ := Option.isSome_iff_exists.mp present
  exact ⟨q,found,c.covered (op,ty) hit q found⟩

def certify (files : Vive.Source.Files) (root : String) : Result (Certificate files root) := do
  let src ← Surface.certify files root
  let checked ← check src.selected.selection
  return ⟨src,checked.down⟩

open FrameOccupancy.Composition

variable [Resources]

/-- Owning and borrowed hash procedures specialized for the same
    declaration return the same final hash from any initial state. -/
theorem Witness.hash_agreement (owned : Witness rs p q .hash ty) (borrowed : Witness rs g b .hashRef ty)
    (typed : Shaped rs (layout rs ty) x) (sized : owned.plan.Sized x) (old seed_ : UInt64)
    (pol : RunPolicy) (m : Memory) :
    let h := owned.plan.hash x
    ∃ left right, Returns p pol left (Machine.frame q (Owned.operand x old)) m true (Owned.operand x h) m ∧
      Returns g pol right (Machine.frame b (single x seed_)) m true (single x h) m := by
  have ready := owned.declared.ready typed sized
  obtain ⟨left,done⟩ := owned.meaning pol m x ready old
  obtain ⟨right,read_⟩ := borrowed.atPlan owned.declared pol m x ready seed_
  exact ⟨left,right,done,read_⟩

/-- A comparison and a separate equality invocation agree on ties.
    The tie is equivalent to identical content streams before hashing. -/
theorem Witness.compare_equal (cmp : Witness rs p q .compareRef ty) (equal : Witness rs g b .equal ty)
    (a : Shaped rs (layout rs ty) x) (ha : cmp.plan.Sized x) (b_ : Shaped rs (layout rs ty) y) (hb : cmp.plan.Sized y)
    (pol : RunPolicy) (m : Memory) :
    ∃ left right tag same,
      Returns p pol left (Machine.frame q (pair x y 1)) m true (pair x y tag) m ∧
      Returns g pol right (Machine.frame b (Owned.both x y)) m same (Owned.both x y) m ∧
      Rank cmp.plan.order x y tag ∧ (tag = 1 ↔ same) ∧
      (same ↔ cmp.plan.stream x = cmp.plan.stream y) ∧ (same → cmp.plan.hash x = cmp.plan.hash y) := by
  have xReady := cmp.declared.ready a ha
  have yReady := cmp.declared.ready b_ hb
  obtain ⟨left,r,done,rank⟩ := cmp.meaning pol m x y xReady yReady
  obtain ⟨right,test⟩ := equal.atPlan cmp.declared pol m x y xReady yReady
  exact ⟨left,right,r,cmp.plan.same x y,done,test,rank,Plan.ranked rank,
    (Plan.stream_iff xReady yReady).symm,Plan.same_hash⟩

end ViveProofs.Libraries.StructuralKeys
