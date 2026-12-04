-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceKeys

/-! Every physical address prefix contributes its label to the
    descendant’s route. Candidate filtering also covers aliases. -/
namespace Vive.Core.Check.Places
open PlaceTree
variable {ps : Places} {i j : Nat} {tree : Branches} {locs : Array Address}

private abbrev loc (locs : Array Address) (i : Nat) := locs[i]?.getD (i,[])

private theorem read (eq : ps.nodes = locs.map (node tree)) :
    ps.get i = node tree (loc locs i) := by
  simp only [get,loc,eq,Array.getElem?_map]
  cases locs[i]? <;> rfl

private theorem descend (tree : Branches) (prev : Node) (path : List Nat) :
    let next := path.foldl (field tree) prev
    next.root = prev.root ∧ next.depth = prev.depth + path.length ∧
    next.fields = path.reverse ++ prev.fields ∧ prev.labels ⊆ next.labels := by
  induction path generalizing prev with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨root,depth,fields,keys⟩ := ih (field tree prev f)
    refine ⟨root,?_,?_,?_⟩
    · simp only [List.foldl_cons,depth,List.length_cons]
      change prev.depth + 1 + fs.length = _
      omega
    · simp only [List.foldl_cons,fields,List.reverse_cons,List.append_assoc]
      rfl
    intro a m
    apply keys
    simp only [field]
    split <;> first | exact .tail _ m | exact m

private theorem physical (tree : Branches) (a : Address) :
    let n := node tree a
    n.root = a.1 ∧ n.depth = a.2.length ∧ n.fields = a.2.reverse := by
  obtain ⟨r,d,fs,_⟩ := descend tree (base a.1) a.2
  exact ⟨r,by simpa [node,base] using d,by simpa [node,base] using fs⟩

private theorem covers (a b : Address) : (node tree a).covers (node tree b) = a.2.isPrefixOf b.2 := by
  obtain ⟨_,da,va⟩ := physical tree a
  obtain ⟨_,db,vb⟩ := physical tree b
  apply Bool.eq_iff_iff.mpr
  rw [Node.covers,va,vb,da,db,beq_iff_eq,List.isPrefixOf_iff_prefix,←List.reverse_suffix,List.suffix_iff_eq_drop]
  simp

private theorem aligned (eq : ps.nodes = locs.map (node tree)) : ps.overlaps i j = Check.overlaps locs i j := by
  simp only [overlaps,read eq,(physical _ _).1,covers,Check.overlaps]
  by_cases same : i = j
  · simp [same]
  simp [same,loc,bne_iff_ne.mpr same]

theorem overlaps_eq (hit : Places.ofSlots slots = some ps) : ps.overlaps i j = Check.overlaps (Slot.addresses slots) i j := by
  unfold ofSlots at hit
  split at hit <;> try contradiction
  cases Option.some.inj hit
  exact aligned (PlaceTree.indexed _ slots)

theorem present (ps : Places) (i : Nat) : ps.label i ∈ ps.path i := by
  obtain ⟨tree,locs,eq⟩ := ps.valid
  have origin : (loc locs i).1 ∈ ps.path i := by
    rw [path,read eq]
    exact (descend tree (base (loc locs i).1) (loc locs i).2).2.2.2 List.mem_cons_self
  unfold label
  cases h : ps.path i
  · rw [h] at origin; contradiction
  exact List.mem_cons_self

private theorem shorter {a b : Address} (same : a.1 = b.1) (part : a.2.isPrefixOf b.2) :
    (node tree a).labels ⊆ (node tree b).labels := by
  obtain ⟨fs,eq⟩ := List.isPrefixOf_iff_prefix.mp part
  simp only [node,←same,←eq,List.foldl_append]
  exact (descend _ _ _).2.2.2

theorem related (hit : ps.overlaps i j) :
    i ≠ j ∧ (ps.label i ∈ ps.path j ∨ ps.label j ∈ ps.path i) := by
  obtain ⟨tree,locs,eq⟩ := ps.valid
  have from_ {i j} (same : (loc locs i).1 = (loc locs j).1)
      (part : (loc locs i).2.isPrefixOf (loc locs j).2) : ps.label i ∈ ps.path j := by
    have self := ps.present i
    simp only [path,read eq] at self ⊢
    exact shorter same part self
  simp only [aligned eq,Check.overlaps,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at hit
  exact ⟨hit.1.1,hit.2.imp (from_ hit.1.2) (from_ hit.1.2.symm)⟩

end Vive.Core.Check.Places
