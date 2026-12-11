-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic
import Vive.Surface.Types.Basic

/-! Nominal equality constraints. Reachability witnesses are erased.
    The executable still uses rank and path compression. -/
namespace Vive.Surface.Elaboration

abbrev Var := Nat

structure Variable where
  parent : Var
  rank : Nat := 0
  type : Option Ty := none
  deriving Inhabited

namespace Unification

abbrev Nodes := Array Variable

/-- Positions outside the allocation prefix are fresh, unrelated variables. -/
@[inline] def cell (nodes : Nodes) (i : Var) : Variable :=
  if h : i < nodes.size then nodes[i] else ⟨i,0,none⟩

theorem cell_put (n : Nodes) (i : Var) (v : Variable) (j : Var) :
    cell (n.set! i v) j = if i = j ∧ i < n.size then v else cell n j := by
  unfold cell
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  by_cases h : j < n.size
  · simp only [h, dif_pos]
    by_cases e : i = j
    · subst i; simp [h]
    · simp [Array.getElem_setIfInBounds_ne h e,e]
  · simp only [h, dite_false]
    by_cases e : i = j
    · subst i; simp [h]
    · simp [e]

@[simp] theorem size_put (n : Nodes) (i : Var) (v : Variable) :
    (n.set! i v).size = n.size := by simp [Array.set!_eq_setIfInBounds]

def parent (n : Nodes) (i : Var) := (cell n i).parent
def Fixed (n : Nodes) (i : Var) := parent n i = i

inductive Path (n : Nodes) (r : Var) : Var → Prop where
  | root : Fixed n r → Path n r r
  | step {i} : parent n i ≠ i → Path n r (parent n i) → Path n r i

def Covered (n : Nodes) := ∀ i, ∃ r, Path n r i

theorem Path.fixed (p : Path n r i) : Fixed n r := by
  induction p with
  | root h => exact h
  | step _ _ ih => exact ih

theorem Path.unique (p : Path n r i) (q : Path n s i) : r = s := by
  induction p with
  | root h =>
    cases q with
    | root _ => rfl
    | step bad _ => exact False.elim (bad h)
  | step h _ ih =>
    cases q with
    | root bad => exact False.elim (h bad)
    | step _ rest => exact ih rest

def SamePaths (n m : Nodes) := ∀ {i r}, Path n r i → Path m r i

theorem Covered.transport (h : Covered n) (same : SamePaths n m) : Covered m := by
  intro i
  obtain ⟨r,p⟩ := h i
  exact ⟨r,same p⟩

theorem sameParents (eq : ∀ i, parent m i = parent n i) : SamePaths n m := by
  intro i r path
  induction path with
  | root h => exact .root ((eq r).trans h)
  | @step i ne _ ih => exact .step (by rwa [eq]) (by rwa [eq])

/-- Updating metadata on a root leaves every path unchanged. -/
theorem metadata (h : v.parent = parent n i) : SamePaths n (n.set! i v) := by
  apply sameParents
  intro j
  unfold parent
  rw [cell_put]
  split
  · next e => rw [← e.1]; exact h
  · rfl

@[inline] def redirect (n : Nodes) (i r : Var) := n.set! i {(cell n i) with parent := r}

theorem redirect_parent (n : Nodes) (i r j : Var) :
    parent (redirect n i r) j = if i = j ∧ i < n.size then r else parent n j := by
  unfold parent redirect
  rw [cell_put]
  split <;> rfl

theorem redirect_type (n : Nodes) (i r j : Var) :
    (cell (redirect n i r) j).type = (cell n j).type := by
  unfold redirect
  rw [cell_put]
  split
  · next e => rw [e.1]
  · rfl

theorem redirect_target (h : Fixed n r) : Fixed (redirect n i r) r := by
  simp only [Fixed, redirect_parent]
  split <;> first | rfl | exact h

theorem redirect_path (h : Fixed n r) (hi : i < n.size) : Path (redirect n i r) r i := by
  let t := redirect_target (i := i) h
  by_cases e : i = r
  · subst i; exact .root t
  · have move : parent (redirect n i r) i = r := by simp [redirect_parent, hi]
    exact .step (by rw [move]; exact Ne.symm e) (by rw [move]; exact .root t)

/-- A shortcut to an existing representative does not change any class. -/
theorem shortcut (p : Path n r i) : SamePaths n (redirect n i r) := by
  intro j s path
  induction path with
  | root h =>
    apply Path.root
    unfold Fixed
    rw [redirect_parent]
    split
    · next e => rw [e.1] at p; exact p.unique (.root h)
    · exact h
  | @step j ne tail ih =>
    by_cases replace : i = j ∧ i < n.size
    · obtain ⟨rfl,hi⟩ := replace
      rw [← p.unique (.step ne tail)]
      exact redirect_path p.fixed hi
    · have eq := redirect_parent n i r j
      rw [if_neg replace] at eq
      exact .step (by rwa [eq]) (by rwa [eq])

private def edge (n : Nodes) (x y : Var) := parent n y = x ∧ x ≠ y

private theorem Path.accessible (h : Path n r i) : Acc (edge n) i := by
  induction h with
  | root fixed =>
    exact .intro _ (fun _ e => False.elim (e.2 (e.1.symm.trans fixed)))
  | step _ _ ih =>
    exact .intro _ (fun _ e => e.1 ▸ ih)

structure Forest where
  nodes : Nodes
  covered : Covered nodes

private structure Search (f : Forest) where
  start : Var

private instance (f : Forest) : WellFoundedRelation (Search f) where
  rel := InvImage (edge f.nodes) Search.start
  wf := InvImage.wf _ ⟨fun i => by obtain ⟨_,path⟩ := f.covered i; exact path.accessible⟩

/-- Reading a shared forest leaves its paths intact. Compressing a path
    would copy the nodes even when the caller discards the new forest. -/
def Forest.readType (f : Forest) (i : Var) : Option Ty :=
  let p := parent f.nodes i
  if _h : p = i then (cell f.nodes i).type else f.readType p
termination_by (⟨i⟩ : Search f)
decreasing_by exact ⟨rfl, _h⟩

theorem Forest.readType_of_path (f : Forest) (path : Path f.nodes root i) :
    f.readType i = (cell f.nodes root).type := by
  induction path with
  | root h => unfold Fixed at h; rw [Forest.readType.eq_1, dif_pos h]
  | step h _ ih => rw [Forest.readType.eq_1, dif_neg h, ih]

/-- Lookup with path compression. Termination follows the parent relation.
    No fuel, checks of the forest or rank computations run during lookup. -/
def chase (f : Forest) (i : Var) : Var × Nodes :=
  let p := parent f.nodes i
  if _h : p = i then (i, f.nodes) else
    let (r,n) := chase f p
    (r,if p == r then n else redirect n i r)
termination_by (⟨i⟩ : Search f)
decreasing_by exact ⟨rfl,_h⟩

structure Compression (n m : Nodes) (i r : Var) : Prop where
  source : Path n r i
  same : SamePaths n m
  types : ∀ j, (cell m j).type = (cell n j).type
  size : m.size = n.size

theorem chase_correct (f : Forest) (i : Var) :
    Compression f.nodes (chase f i).2 i (chase f i).1 := by
  obtain ⟨r,h⟩ := f.covered i
  induction h with
  | root h =>
    simp only [Fixed] at h
    rw [chase.eq_1, dif_pos h]
    exact ⟨.root h,fun p => p,fun _ => rfl,rfl⟩
  | @step i ne p ih =>
    rw [chase.eq_1, dif_neg ne]
    generalize pair : chase f (parent f.nodes i) = result at *
    obtain ⟨root,n⟩ := result
    have reached : Path f.nodes root i := .step ne ih.source
    dsimp only
    split
    · exact ⟨reached,ih.same,ih.types,ih.size⟩
    · refine ⟨reached,fun p => shortcut (ih.same reached) (ih.same p),?_,?_⟩
      · intro j; exact (redirect_type n i root j).trans (ih.types j)
      · exact (size_put ..).trans ih.size

structure Found (f : Forest) (i : Var) where
  index : Var
  forest : Forest
  trace : Compression f.nodes forest.nodes i index

@[inline] def Forest.find (f : Forest) (i : Var) : Found f i :=
  let found := chase f i
  let h := chase_correct f i
  ⟨found.1, ⟨found.2, f.covered.transport h.same⟩, h⟩

theorem Found.fixed (x : Found f i) : Fixed x.forest.nodes x.index :=
  (x.trace.same x.trace.source).fixed

def empty : Forest := ⟨#[], by intro i; exact ⟨i, .root (by simp [Fixed,parent,cell])⟩⟩
instance : Inhabited Forest := ⟨empty⟩

theorem cell_push (n : Nodes) (v : Variable) (j : Var) :
    cell (n.push v) j = if n.size = j then v else cell n j := by
  unfold cell
  by_cases e : n.size = j
  · subst j; simp [Array.getElem_push]
  · by_cases h : j < n.size
    · have h' : j < (n.push v).size := by rw [Array.size_push]; exact Nat.lt_succ_of_lt h
      rw [if_neg e, dif_pos h, dif_pos h', Array.getElem_push, dif_pos h]
    · have h' : ¬j < (n.push v).size := by
        rw [Array.size_push]
        exact fun le => (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ le)).elim (e ∘ Eq.symm) h
      rw [if_neg e, dif_neg h, dif_neg h']

def Forest.push (f : Forest) (t : Option Ty) : Forest :=
  ⟨f.nodes.push ⟨f.nodes.size,0,t⟩, f.covered.transport (sameParents (by
    intro j
    unfold parent
    rw [cell_push]
    split
    · next e => subst j; simp [cell]
    · rfl))⟩

def Forest.setType (f : Forest) (i : Var) (t : Ty) : Forest :=
  let v := {(cell f.nodes i) with type := some t}
  ⟨f.nodes.set! i v, f.covered.transport (metadata (v := v) rfl)⟩

def Forest.raise (f : Forest) (i : Var) : Forest :=
  let v := cell f.nodes i
  let u := {v with rank := v.rank+1}
  ⟨f.nodes.set! i u, f.covered.transport (metadata (v := u) rfl)⟩

theorem raised (h : Fixed f.nodes i) : Fixed (Forest.raise f i).nodes i :=
  (metadata (v := {(cell f.nodes i) with rank := (cell f.nodes i).rank+1}) rfl (.root h)).fixed

theorem Covered.link (valid : Covered n) (target : Fixed n r) : Covered (redirect n i r) := by
  intro j
  obtain ⟨s,p⟩ := valid j
  induction p with
  | root h =>
    by_cases e : i = s ∧ i < n.size
    · obtain ⟨rfl,b⟩ := e
      exact ⟨r, redirect_path target b⟩
    · exact ⟨s,.root (by unfold Fixed; rw [redirect_parent,if_neg e]; exact h)⟩
  | @step j ne _ ih =>
    by_cases e : i = j ∧ i < n.size
    · obtain ⟨rfl,b⟩ := e
      exact ⟨r,redirect_path target b⟩
    · obtain ⟨t,q⟩ := ih
      have same := redirect_parent n i r j
      rw [if_neg e] at same
      exact ⟨t,.step (by rwa [same]) (by rwa [same])⟩

def Forest.link (f : Forest) (i r : Var) (target : Fixed f.nodes r) : Forest :=
  ⟨redirect f.nodes i r, f.covered.link target⟩

structure Clash (α : Type) where
  left : Ty
  right : Ty
  state : α

def Forest.assign (f : Forest) (i : Var) (ty : Ty) : Except (Clash Forest) Forest :=
  match (cell f.nodes i).type with
  | some old => if old == ty then .ok f else .error ⟨old,ty,f⟩
  | none => .ok (f.setType i ty)

/-- Return the surviving and retired classes so discovery can merge their subscribers. -/
def Forest.join (f : Forest) (i j : Var) (a : Fixed f.nodes i) (b : Fixed f.nodes j) :
    Forest × Var × Var :=
  let x := cell f.nodes i
  let y := cell f.nodes j
  if x.rank == y.rank then ((f.raise i).link j i (raised a),i,j)
  else if x.rank > y.rank then (f.link j i a,i,j)
  else (f.link i j b,j,i)

def Forest.union (f : Forest) (i j : Var) (a : Fixed f.nodes i) (b : Fixed f.nodes j) : Except (Clash Forest) Forest :=
  if i == j then .ok f else
    let x := cell f.nodes i
    let y := cell f.nodes j
    match x.type,y.type with
    | some l,some r => if l == r then .ok f else .error ⟨l,r,f⟩
    | some _,none => .ok (f.link j i a)
    | none,some _ => .ok (f.link i j b)
    | none,none => .ok (f.join i j a b).1

inductive Equation where
  | equal (x y : Var)
  | exact (x : Var) (t : Ty)

def Forest.solve (f : Forest) : Equation → Except (Clash Forest) Forest
  | .exact i t =>
    let x := f.find i
    x.forest.assign x.index t
  | .equal i j =>
    let x := f.find i
    let y := x.forest.find j
    y.forest.union x.index y.index (y.trace.same (.root x.fixed)).fixed y.fixed

/-- Discovery subscribes bodies to untyped classes. Only a new concrete
    type wakes a subscriber. Ordinary checking diagnoses conflicts. -/
inductive Update where
  | unchanged
  | typed (index : Var)
  | joined (root child : Var)

/-- Union changes parents and ranks but preserves each cell's annotation.
    Derive the event from the new forest so union can update its array in place. -/
def Forest.event (f : Forest) (i j : Var) : Update :=
  let left := (cell f.nodes i).type.isSome
  let right := (cell f.nodes j).type.isSome
  if i == j || (left && right) then .unchanged
  else if left then .typed j
  else if right then .typed i
  else if parent f.nodes i == i then .joined i j
  else .joined j i

def Forest.learn (f : Forest) (a b : Var) : Forest × Update :=
  let x := f.find a
  let y := x.forest.find b
  let i := x.index
  let j := y.index
  match y.forest.union i j (y.trace.same (.root x.fixed)).fixed y.fixed with
  | .error clash => (clash.state,.unchanged)
  | .ok next => (next,next.event i j)

structure Store where
  forest : Forest := empty
  concrete : Std.HashMap Ty Var := {}
  deriving Inhabited

/-- A ground type can share a cell. An untyped request always gets a
    fresh variable. Lexical bindings and constants remain site-specific. -/
def Store.fresh (s : Store) (type : Option Ty) : Var × Store :=
  let i := s.forest.nodes.size
  match type with
  | none => (i, {s with forest := s.forest.push none})
  | some t =>
    match s.concrete[t]? with
    | some v => (v,s)
    | none => (i, ⟨s.forest.push type,s.concrete.insert t i⟩)

def Store.root (s : Store) (i : Var) : Var × Store :=
  let x := s.forest.find i
  (x.index,{s with forest := x.forest})

def Store.typeOf (s : Store) (i : Var) : Option Ty × Store :=
  let (r,t) := s.root i
  ((cell t.forest.nodes r).type,t)

/-- Return the compressed forest on both outcomes. Keeping a second
    reference for a possible diagnostic would copy the array on every union. -/
def Store.solve (s : Store) (e : Equation) : Except (Clash Store) Store :=
  match s.forest.solve e with
  | .ok forest => .ok {s with forest}
  | .error c => .error ⟨c.left, c.right, {s with forest := c.state}⟩

end Unification
end Vive.Surface.Elaboration
