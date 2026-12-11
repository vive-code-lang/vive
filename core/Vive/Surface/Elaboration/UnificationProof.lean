-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas
import Vive.Surface.Elaboration.Unification

/-! A solution assigns a Surface type to each variable. An equation means
    equality of those types, independently of which root the solver chooses. -/
namespace Vive.Surface.Elaboration.Unification

abbrev Assignment := Var → Ty

def Equation.holds (σ : Assignment) : Equation → Prop
  | .equal i j => σ i = σ j
  | .exact i ty => σ i = ty

def Equation.scoped (n : Nat) : Equation → Prop
  | .equal i j => i < n ∧ j < n
  | .exact i _ => i < n

def Bounded (n : Nodes) := ∀ {i r}, Path n r i → i < n.size → r < n.size

structure Fits (n : Nodes) (σ : Assignment) : Prop where
  same : ∀ {i r}, Path n r i → σ i = σ r
  typed : ∀ {r t}, Fixed n r → (cell n r).type = some t → σ r = t

def Meaning := Assignment → Prop

/-- The allocation prefix and typed-cell cache remain valid at any interleaving
    of fresh requests, equations and queries. -/
structure Valid (s : Store) : Prop where
  bounded : Bounded s.forest.nodes
  interned : ∀ {ty i}, s.concrete[ty]? = some i →
    i < s.forest.nodes.size ∧ ∀ σ, Fits s.forest.nodes σ → σ i = ty

theorem SamePaths.back (c : Covered n) (h : SamePaths n m) : SamePaths m n := by
  intro i r p
  obtain ⟨s,q⟩ := c i
  rw [p.unique (h q)]
  exact q

theorem Fits.pull (paths : SamePaths n m) (types : ∀ i, (cell m i).type = (cell n i).type)
    (sat : Fits m σ) : Fits n σ := by
  exact ⟨fun p => sat.same (paths p), fun h t => sat.typed (paths (.root h)).fixed ((types _).trans t)⟩

structure Preserves (f g : Forest) : Prop where
  size : g.nodes.size = f.nodes.size
  bounded : Bounded f.nodes → Bounded g.nodes
  models : ∀ σ, Fits g.nodes σ ↔ Fits f.nodes σ

theorem preserves_of_paths (f g : Forest) (size : g.nodes.size = f.nodes.size)
    (same : SamePaths f.nodes g.nodes) (types : ∀ i, (cell g.nodes i).type = (cell f.nodes i).type) :
    Preserves f g := by
  let back : SamePaths g.nodes f.nodes := same.back f.covered
  exact ⟨size,fun b _ _ p i => size.symm ▸ b (back p) (size ▸ i),
    fun _ => ⟨Fits.pull same types,Fits.pull back (fun j => (types j).symm)⟩⟩

theorem Found.preserves (x : Found f i) : Preserves f x.forest :=
  preserves_of_paths _ _ x.trace.size x.trace.same x.trace.types

/-- Any free component can receive the type selected for its root. This
    witness establishes consistency, and gives countermodels for ambiguity. -/
def Forest.resolve (f : Forest) (free : Assignment) : Assignment := fun i =>
  let r := (f.find i).index
  (cell f.nodes r).type.getD (free r)

theorem resolve_fits (f : Forest) (free : Assignment) : Fits f.nodes (f.resolve free) := by
  constructor
  · intro i r path
    unfold Forest.resolve
    rw [(f.find i).trace.source.unique path, (f.find r).trace.source.unique (.root path.fixed)]
  · intro r t fixed typed
    unfold Forest.resolve
    rw [(f.find r).trace.source.unique (.root fixed)]
    simp [typed]

/-- Resolving the free classes from a solution recovers it everywhere. -/
theorem Fits.resolve {f : Forest} (sat : Fits f.nodes σ) : σ = f.resolve σ := by
  funext i
  let x := f.find i
  change σ i = (cell f.nodes x.index).type.getD (σ x.index)
  rw [sat.same x.trace.source]
  cases e : (cell f.nodes x.index).type with
  | none => rfl
  | some _ => exact sat.typed x.trace.source.fixed e

theorem known_iff (f : Forest) (i : Var) (ty : Ty) :
    (cell (f.find i).forest.nodes (f.find i).index).type = some ty ↔
    ∀ σ, Fits f.nodes σ → σ i = ty := by
  rw [(f.find i).trace.types]
  constructor
  · intro h σ sat
    let path := (f.find i).trace.source
    exact (sat.same path).trans (sat.typed path.fixed h)
  · intro all
    have each (t : Ty) := all (f.resolve (fun _ => t)) (resolve_fits f (fun _ => t))
    cases e : (cell f.nodes (f.find i).index).type with
    | some t => simpa [Forest.resolve,e] using each t
    | none =>
      have one := each (.named "Bool")
      have two := each .rawWord
      simp only [Forest.resolve,e, Option.getD_none] at one two
      cases one.trans two.symm

theorem raise_paths (f : Forest) (i : Var) : SamePaths f.nodes (f.raise i).nodes :=
  metadata (v := {(cell f.nodes i) with rank := (cell f.nodes i).rank+1}) rfl

theorem raise_types (f : Forest) (i j : Var) :
    (cell (f.raise i).nodes j).type = (cell f.nodes j).type := by
  simp only [Forest.raise,cell_put]
  split
  · next h => rw [h.1]
  · rfl

theorem link_types (f : Forest) (i j : Var) (h : Fixed f.nodes j) (k : Var) :
    (cell (f.link i j h).nodes k).type = (cell f.nodes k).type := redirect_type f.nodes i j k

theorem join_types (f : Forest) (i j : Var) (a : Fixed f.nodes i) (b : Fixed f.nodes j) (k : Var) :
    (cell (f.join i j a b).1.nodes k).type = (cell f.nodes k).type := by
  unfold Forest.join
  dsimp only
  split
  · rw [link_types,raise_types]
  · split <;> rw [link_types]

private theorem raise_preserves (f : Forest) (i : Var) : Preserves f (f.raise i) :=
  preserves_of_paths _ _ (size_put ..) (raise_paths f i) (raise_types f i)

theorem redirect_class (a : Fixed n i) (b : Fixed n j) (bound : i < n.size)
    (p : Path n r k) : Path (redirect n i j) (if r = i then j else r) k := by
  induction p with
  | root h =>
    by_cases e : r = i
    · subst r; rw [if_pos rfl]; exact redirect_path b bound
    · rw [if_neg e]
      exact .root (by unfold Fixed; rw [redirect_parent, if_neg (fun h => e h.1.symm)]; exact h)
  | @step x ne p ih =>
    have neq : i ≠ x := by intro same; subst i; exact ne a
    have h := redirect_parent n i j x
    rw [if_neg (fun e => neq e.1)] at h
    exact .step (by rwa [h]) (by rwa [h])

private theorem redirect_bounded (c : Covered n) (sc : Bounded n) (a : Fixed n i)
    (b : Fixed n j) (ib : i < n.size) (jb : j < n.size) : Bounded (redirect n i j) := by
  intro k r p bk
  have size : (redirect n i j).size = n.size := size_put ..
  rw [size] at bk ⊢
  obtain ⟨s,q⟩ := c k
  rw [p.unique (redirect_class a b ib q)]
  split
  · exact jb
  · exact sc q bk

private theorem redirect_fits (c : Covered n) (a : Fixed n i) (b : Fixed n j)
    (bound : i < n.size) (unknown : (cell n i).type = none) (σ : Assignment) :
    Fits (redirect n i j) σ ↔ Fits n σ ∧ σ i = σ j := by
  constructor
  · intro sat
    have uv := sat.same (redirect_path b bound)
    refine ⟨⟨?_,?_⟩,uv⟩
    · intro k r p
      have eq := sat.same (redirect_class a b bound p)
      by_cases e : r = i
      · rw [if_pos e] at eq
        rw [e]; exact eq.trans uv.symm
      · rwa [if_neg e] at eq
    · intro r t fixed ty
      have e : r ≠ i := by
        intro eq; rw [eq,unknown] at ty; cases ty
      have p := redirect_class a b bound (.root fixed)
      rw [if_neg e] at p
      exact sat.typed p.fixed ((redirect_type ..).trans ty)
  · rintro ⟨sat,uv⟩
    constructor
    · intro k r p
      obtain ⟨s,q⟩ := c k
      rw [p.unique (redirect_class a b bound q),sat.same q]
      split
      · next e => rwa [e]
      · rfl
    · intro r t fixed ty
      rw [redirect_type] at ty
      have e : i ≠ r := by intro eq; rw [← eq,unknown] at ty; cases ty
      unfold Fixed at fixed
      rw [redirect_parent, if_neg (fun h => e h.1)] at fixed
      exact sat.typed fixed ty

private theorem set_paths (f : Forest) (i : Var) (t : Ty) :
    SamePaths f.nodes (f.setType i t).nodes := metadata (v := {(cell f.nodes i) with type := some t}) rfl

private theorem set_types (f : Forest) (i j : Var) (t : Ty) (bound : i < f.nodes.size) :
    (cell (f.setType i t).nodes j).type = if i = j then some t else (cell f.nodes j).type := by
  simp only [Forest.setType,cell_put,bound,and_true]
  split <;> rfl

private theorem exact_fits (f g : Forest) (i : Var) (t : Option Ty)
    (same : SamePaths f.nodes g.nodes) (a : Fixed f.nodes i) (free : (cell f.nodes i).type = none)
    (types : ∀ j, (cell g.nodes j).type = if i = j then t else (cell f.nodes j).type) :
    Fits g.nodes σ ↔ Fits f.nodes σ ∧ ∀ u, t = some u → σ i = u := by
  let back : SamePaths g.nodes f.nodes := same.back f.covered
  constructor
  · intro sat
    refine ⟨⟨fun p => sat.same (same p),?_⟩,?_⟩
    · intro r u fixed eq
      have e : i ≠ r := by intro he; rw [← he,free] at eq; cases eq
      exact sat.typed (same (.root fixed)).fixed (by rw [types,if_neg e]; exact eq)
    · intro u typed
      exact sat.typed (same (.root a)).fixed (by rw [types,if_pos rfl,typed])
  · rintro ⟨sat,h⟩
    refine ⟨fun p => sat.same (back p),?_⟩
    intro r u fixed ty
    rw [types] at ty
    split at ty
    · next e => rw [← e]; exact h u ty
    · exact sat.typed (back (.root fixed)).fixed ty

/-- Success retains precisely the solutions of the new equation. Failure
    proves that no such solution exists. -/
def Correct (f : Forest) (goal : Meaning) : Except (Clash Forest) Forest → Prop
  | .ok g => g.nodes.size = f.nodes.size ∧ Bounded g.nodes ∧
      ∀ σ, Fits g.nodes σ ↔ Fits f.nodes σ ∧ goal σ
  | .error _ => ∀ σ, Fits f.nodes σ → ¬goal σ

private theorem Correct.before (ok : Correct g goal result) (same : Preserves f g)
    (rel : ∀ σ, Fits f.nodes σ → (goal σ ↔ other σ)) : Correct f other result := by
  cases result with
  | error _ => exact fun σ h y => ok σ ((same.models σ).mpr h) ((rel σ h).mpr y)
  | ok m =>
    obtain ⟨size,b,models⟩ := ok
    refine ⟨size.trans same.size,b,fun σ => ?_⟩
    rw [models σ,same.models σ]
    exact ⟨fun ⟨sat,g⟩ => ⟨sat,(rel σ sat).mp g⟩,fun ⟨sat,g⟩ => ⟨sat,(rel σ sat).mpr g⟩⟩

private theorem unchanged (b : Bounded f.nodes) (h : ∀ σ, Fits f.nodes σ → goal σ) :
    Correct f goal (.ok f) :=
  ⟨rfl,b,fun σ => ⟨fun sat => ⟨sat,h σ sat⟩,And.left⟩⟩

private theorem assign_correct (f : Forest) (i : Var) (t : Ty) (a : Fixed f.nodes i)
    (b : Bounded f.nodes) (bound : i < f.nodes.size) :
    Correct f (fun σ => σ i = t) (f.assign i t) := by
  unfold Forest.assign
  cases e : (cell f.nodes i).type with
  | some old =>
    dsimp
    split
    · next eq => exact unchanged b fun _ h => (h.typed a e).trans (eq_of_beq eq)
    · next ne =>
      intro σ sat h
      exact ne (beq_iff_eq.mpr ((sat.typed a e).symm.trans h))
  | none =>
    let size : (f.setType i t).nodes.size = f.nodes.size := size_put ..
    let back : SamePaths (f.setType i t).nodes f.nodes := SamePaths.back f.covered (set_paths f i t)
    refine ⟨size,fun {_ _} p h => size.symm ▸ b (back p) (size ▸ h),fun σ => ?_⟩
    rw [exact_fits f _ i (some t) (set_paths f i t) a e (fun j => set_types f i j t bound)]
    simp

private theorem link_correct (f : Forest) (i j : Var) (a : Fixed f.nodes i) (b : Fixed f.nodes j)
    (sc : Bounded f.nodes) (ib : i < f.nodes.size) (jb : j < f.nodes.size)
    (free : (cell f.nodes i).type = none) : Correct f (fun σ => σ i = σ j) (.ok (f.link i j b)) :=
  ⟨size_put .., redirect_bounded f.covered sc a b ib jb, redirect_fits f.covered a b ib free⟩

private theorem flip (h : Correct f (fun σ => σ j = σ i) result) :
    Correct f (fun σ => σ i = σ j) result :=
  h.before ⟨rfl,id,fun _ => Iff.rfl⟩ (fun _ _ => eq_comm)

private theorem join_correct (f : Forest) (i j : Var) (a : Fixed f.nodes i) (b : Fixed f.nodes j)
    (sc : Bounded f.nodes) (ib : i < f.nodes.size) (jb : j < f.nodes.size)
    (x : (cell f.nodes i).type = none) (y : (cell f.nodes j).type = none) :
    Correct f (fun σ => σ i = σ j) (.ok (f.join i j a b).1) := by
  unfold Forest.join
  dsimp only
  split
  · let same := raise_preserves f i
    have h := link_correct (f.raise i) j i ((raise_paths f i (.root b)).fixed) (raised a)
      (same.bounded sc) (same.size.symm ▸ jb) (same.size.symm ▸ ib) ((raise_types f i j).trans y)
    exact (flip h).before same (fun _ _ => Iff.rfl)
  · split
    · exact flip (link_correct f j i b a sc jb ib y)
    · exact link_correct f i j a b sc ib jb x

private theorem union_correct (f : Forest) (i j : Var) (a : Fixed f.nodes i) (b : Fixed f.nodes j)
    (sc : Bounded f.nodes) (ib : i < f.nodes.size) (jb : j < f.nodes.size) :
    Correct f (fun σ => σ i = σ j) (f.union i j a b) := by
  unfold Forest.union
  split
  · next eq => exact unchanged sc fun σ _ => congrArg σ (eq_of_beq eq)
  · dsimp only
    cases x : (cell f.nodes i).type <;> cases y : (cell f.nodes j).type
    · exact join_correct f i j a b sc ib jb x y
    · exact link_correct f i j a b sc ib jb x
    · exact flip (link_correct f j i b a sc jb ib y)
    · dsimp
      split
      · next eq =>
        exact unchanged sc fun _ h => (h.typed a x).trans ((eq_of_beq eq).trans (h.typed b y).symm)
      · next ne =>
        intro σ sat h
        exact ne (beq_iff_eq.mpr ((sat.typed a x).symm.trans (h.trans (sat.typed b y))))

theorem solve_correct (f : Forest) (e : Equation) (valid : Bounded f.nodes)
    (scope : e.scoped f.nodes.size) : Correct f (fun σ => e.holds σ) (f.solve e) := by
  cases e with
  | exact i ty =>
    let x := f.find i
    have b := valid x.trace.source scope
    have h := assign_correct x.forest x.index ty x.fixed (x.preserves.bounded valid) (x.trace.size.symm ▸ b)
    exact h.before x.preserves (by intro σ sat; simp [Equation.holds,sat.same x.trace.source])
  | equal i j =>
    let x := f.find i
    let y := x.forest.find j
    let sc : Bounded x.forest.nodes := x.preserves.bounded valid
    have ib := valid x.trace.source scope.1
    have jb := sc y.trace.source (x.trace.size.symm ▸ scope.2)
    have h := union_correct y.forest x.index y.index (y.trace.same (.root x.fixed)).fixed y.fixed
      (y.preserves.bounded sc) (y.trace.size.symm ▸ x.trace.size.symm ▸ ib) (y.trace.size.symm ▸ jb)
    have after := h.before (other := fun σ => σ x.index = σ j) y.preserves
      (by intro σ sat; dsimp only; rw [sat.same y.trace.source])
    exact after.before x.preserves (by intro σ sat; simp [Equation.holds,sat.same x.trace.source])

def Store.size (s : Store) := s.forest.nodes.size

structure Represents (s : Store) (prior : Meaning) : Prop where
  valid : Valid s
  models : ∀ σ, Fits s.forest.nodes σ ↔ prior σ

theorem Represents.satisfiable (h : Represents s prior) : ∃ σ, prior σ :=
  ⟨_,(h.models _).mp (resolve_fits _ (fun _ => .named "Bool"))⟩

theorem represents_empty : Represents {} (fun _ => True) := by
  refine ⟨⟨?_,?_⟩,fun σ => iff_true_intro ?_⟩
  · intro i r p bound; cases bound
  · intro t i found; simp [Std.HashMap.getElem?_empty] at found
  · constructor
    · intro i r path
      rw [path.unique (.root (by simp [Fixed,parent,cell,empty]))]
    · intro r t _ ty
      simp [cell,empty] at ty

private theorem Valid.reuse (h : Valid s) (bound : Bounded f.nodes) (size : s.size ≤ f.nodes.size)
    (sat : ∀ σ, Fits f.nodes σ → Fits s.forest.nodes σ) : Valid {s with forest := f} := by
  refine ⟨bound, ?_⟩
  intro t i key
  obtain ⟨b,known⟩ := h.interned key
  exact ⟨Nat.lt_of_lt_of_le b size, fun σ sol => known σ (sat σ sol)⟩

theorem Represents.root (h : Represents s prior) (v : Var) :
    Represents (s.root v).2 prior := by
  have same := (s.forest.find v).preserves
  exact ⟨h.valid.reuse (same.bounded h.valid.bounded) (Nat.le_of_eq same.size.symm)
    (fun σ => (same.models σ).mp),fun σ => (same.models σ).trans (h.models σ)⟩

theorem Represents.typeOf (h : Represents s prior) (v : Var) (ty : Ty) :
    (s.typeOf v).1 = some ty ↔ ∀ σ, prior σ → σ v = ty := by
  unfold Store.typeOf Store.root
  dsimp only
  rw [known_iff]
  simp only [h.models]

def annotates (t : Option Ty) (i : Var) (σ : Assignment) := ∀ ty, t = some ty → σ i = ty

theorem push_paths (f : Forest) (t : Option Ty) : SamePaths f.nodes (f.push t).nodes := by
  apply sameParents
  intro j
  simp only [parent,Forest.push,cell_push]
  split
  · next e => subst j; simp [cell]
  · rfl

theorem push_bound (f : Forest) (t : Option Ty) (b : Bounded f.nodes) :
    Bounded (f.push t).nodes := by
  intro i r p bound
  have old := SamePaths.back f.covered (push_paths f t) p
  simp only [Forest.push, Array.size_push] at bound ⊢
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ bound) with eq|lt
  · subst i
    rw [old.unique (.root (by simp [Fixed,parent,cell]))]
    exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (b old lt)

theorem push_fits (f : Forest) (t : Option Ty) (σ : Assignment) :
    Fits (f.push t).nodes σ ↔ Fits f.nodes σ ∧ annotates t f.nodes.size σ := by
  apply exact_fits f (f.push t) _ _ (push_paths f t) (by simp [Fixed,parent,cell]) (by simp [cell])
  intro j
  simp only [Forest.push,cell_push]
  split <;> rfl

private theorem pushed (h : Represents s prior) (t : Option Ty) :
    Represents {s with forest := s.forest.push t} (fun σ => prior σ ∧ annotates t s.size σ) := by
  have same := push_fits s.forest t
  exact ⟨h.valid.reuse (push_bound _ _ h.valid.bounded) (by simp [Store.size, Forest.push])
      (fun σ fit => ((same σ).mp fit).1),
    fun σ => (same σ).trans (and_congr_left (fun _ => h.models σ))⟩

theorem Represents.fresh (h : Represents s prior) (t : Option Ty) :
    let (v,m) := s.fresh t
    v < m.size ∧ s.size ≤ m.size ∧ (t = none → v = s.size) ∧
    Represents m (fun σ => prior σ ∧ annotates t v σ) := by
  cases t with
  | none =>
    exact ⟨by simp [Store.size,Forest.push],by simp [Store.size,Forest.push],fun _ => rfl,pushed h none⟩
  | some t =>
    simp only [Store.fresh]
    cases key : s.concrete[t]? with
    | some i =>
      obtain ⟨hi,typed⟩ := h.valid.interned key
      refine ⟨hi,Nat.le_refl _,by simp,h.valid,fun σ => ?_⟩
      exact ⟨fun sat => ⟨(h.models σ).mp sat,by simpa [annotates] using typed σ sat⟩,
        fun sat => (h.models σ).mpr sat.1⟩
    | none =>
      let row := pushed h (some t)
      have usable : s.size < (s.forest.push (some t)).nodes.size := by simp [Store.size,Forest.push]
      refine ⟨usable,Nat.le_of_lt usable,by simp,⟨row.valid.bounded,?_⟩,row.models⟩
      intro u i key
      simp only [Std.HashMap.getElem?_insert,beq_iff_eq] at key
      split at key
      · next eq =>
        subst u
        cases key
        exact ⟨usable,fun σ sol => ((row.models σ).mp sol).2 t rfl⟩
      · exact row.valid.interned key

def Decides (n : Nat) (goal : Meaning) : Except ε Store → Prop
  | .ok s => s.size = n ∧ Represents s goal
  | .error _ => ¬∃ σ, goal σ

theorem Represents.solve (h : Represents s prior) (e : Equation) (sc : e.scoped s.size) :
    Decides s.size (fun σ => prior σ ∧ e.holds σ) (s.solve e) := by
  have step := solve_correct s.forest e h.valid.bounded sc
  unfold Store.solve
  cases eq : s.forest.solve e with
  | error clash =>
    rw [eq] at step
    rintro ⟨σ,sat,goal⟩
    exact step σ ((h.models σ).mpr sat) goal
  | ok f =>
    rw [eq] at step
    obtain ⟨size,bound,models⟩ := step
    exact ⟨size,h.valid.reuse bound (Nat.le_of_eq size.symm) (fun σ fit => ((models σ).mp fit).1),
      fun σ => (models σ).trans (and_congr_left (fun _ => h.models σ))⟩

theorem Decides.complete (h : Decides n goal result) :
    (∃ s, result = .ok s) ↔ ∃ σ, goal σ := by
  cases result with
  | error k => exact ⟨(fun ⟨_,e⟩ => nomatch e),fun yes => (h yes).elim⟩
  | ok s => exact ⟨fun _ => h.2.satisfiable,fun _ => ⟨s,rfl⟩⟩

theorem Represents.change (h : Represents s p) (eq : ∀ σ, p σ ↔ q σ) : Represents s q :=
  ⟨h.valid,fun σ => (h.models σ).trans (eq σ)⟩

theorem Decides.change (h : Decides n p result) (eq : ∀ σ, p σ ↔ q σ) : Decides n q result := by
  cases result with
  | ok s => exact ⟨h.1,h.2.change eq⟩
  | error e => exact fun ⟨σ,sat⟩ => h ⟨σ,(eq σ).mpr sat⟩

/-- Compose the solver's steps without requiring a particular order. -/
theorem fold_decides {apply : Store → α → Except ε Store} {goal : α → Meaning} {allocated : Nat → α → Prop}
    (step : ∀ {s prior}, Represents s prior → ∀ x, allocated s.size x →
      Decides s.size (fun σ => prior σ ∧ goal x σ) (apply s x))
    (h : Represents s prior) (xs : List α) (scope : ∀ x ∈ xs, allocated s.size x) :
    Decides s.size (fun σ => prior σ ∧ ∀ x ∈ xs, goal x σ) (xs.foldlM apply s) := by
  induction xs generalizing prior s with
  | nil => exact ⟨rfl,h.change (by simp)⟩
  | cons x xs ih =>
    have one := step h x (scope x (by simp))
    simp only [List.foldlM_cons]
    cases result : apply s x with
    | error err =>
      rw [result] at one
      exact fun ⟨σ,sol,all⟩ => one ⟨σ,sol,all x (by simp)⟩
    | ok t =>
      rw [result] at one
      obtain ⟨size,next⟩ := one
      have tail := ih next (fun y hy => size.symm ▸ scope y (by simp [hy]))
      rw [size] at tail
      exact tail.change (by simp [and_assoc])

theorem Represents.equations (h : Represents s prior) (es : List Equation)
    (scope : ∀ e ∈ es, e.scoped s.size) :
    Decides s.size (fun σ => prior σ ∧ ∀ e ∈ es, e.holds σ) (es.foldlM Store.solve s) :=
  fold_decides (goal := fun e σ => Equation.holds σ e) (allocated := Equation.scoped) Represents.solve h es scope

theorem equations_complete (h : Represents s prior) (es : List Equation)
    (scope : ∀ e ∈ es, e.scoped s.size) :
    (∃ t, es.foldlM Store.solve s = .ok t) ↔ ∃ σ, prior σ ∧ ∀ e ∈ es, e.holds σ :=
  (h.equations es scope).complete

/-- Refusal and ambiguity are different. An unassigned component permits
    every choice of a type before side conditions are imposed. -/
theorem Represents.unassigned (h : Represents s prior) (unresolved : (s.typeOf i).1 = none)
    (t : Ty) : ∃ σ, prior σ ∧ σ i = t := by
  let σ := s.forest.resolve fun _ => t
  refine ⟨σ,(h.models σ).mp (resolve_fits ..),?_⟩
  simp only [Store.typeOf,Store.root] at unresolved
  rw [(s.forest.find i).trace.types] at unresolved
  simp [σ,Forest.resolve,unresolved]

/-- A principal solution. Choosing a type for each free class generates
    every model. Choices for an anchored class cannot change its type. -/
theorem Represents.principal (h : Represents s prior) (σ : Assignment) :
    prior σ ↔ ∃ free, σ = s.forest.resolve free := by
  constructor
  · intro ok
    exact ⟨σ,((h.models σ).mpr ok).resolve⟩
  · rintro ⟨free,rfl⟩
    exact (h.models _).mp (resolve_fits ..)

private theorem union_error (f : Forest) (i j : Var) (a : Fixed f.nodes i) (b : Fixed f.nodes j)
    (bad : f.union i j a b = .error clash) : clash.state = f := by
  unfold Forest.union at bad
  split at bad
  · cases bad
  · dsimp only at bad
    split at bad <;> (try split at bad) <;> cases bad; rfl

/-- Each transfer in private-input discovery preserves exactly the solutions
    of a compatible equation. An incompatible equation cannot change a
    class or wake a body. Ordinary body checking diagnoses the conflict. -/
theorem learn_correct (f : Forest) (i j : Var) (b : Bounded f.nodes)
    (left : i < f.nodes.size) (right : j < f.nodes.size) :
    let result := f.learn i j
    Correct f (fun σ => σ i = σ j) (.ok result.1) ∨
    ((∀ σ, Fits f.nodes σ → σ i ≠ σ j) ∧ Preserves f result.1 ∧ result.2 = .unchanged) := by
  have solved := solve_correct f (.equal i j) b ⟨left,right⟩
  let x := f.find i
  let y := x.forest.find j
  unfold Forest.learn
  simp only [Forest.solve, Equation.holds] at solved
  dsimp only
  cases result : y.forest.union x.index y.index (y.trace.same (.root x.fixed)).fixed y.fixed with
  | ok g =>
    rw [result] at solved
    dsimp only
    exact .inl solved
  | error clash =>
    rw [result] at solved
    dsimp only
    rw [union_error _ _ _ _ _ result]
    exact .inr ⟨solved,⟨y.trace.size.trans x.trace.size,
      fun a => y.preserves.bounded (x.preserves.bounded a),
      fun σ => (y.preserves.models σ).trans (x.preserves.models σ)⟩,rfl⟩

/-- Linking an untyped root keeps every old class equation. A link
    outside the allocated prefix has no effect on the nodes. -/
private theorem link_retains {f : Forest} (src : Fixed f.nodes i) (dst : Fixed f.nodes j)
    (unknown : (cell f.nodes i).type = none) (sat : Fits (f.link i j dst).nodes σ) : Fits f.nodes σ := by
  by_cases b : i < f.nodes.size
  · exact ((redirect_fits f.covered src dst b unknown σ).mp sat).1
  simpa [Forest.link, redirect, Array.set!_eq_setIfInBounds, Array.setIfInBounds, b] using sat

private theorem join_retains {f : Forest} (a : Fixed f.nodes i) (b : Fixed f.nodes j)
    (left : (cell f.nodes i).type = none) (right : (cell f.nodes j).type = none)
    (sat : Fits (f.join i j a b).1.nodes σ) : Fits f.nodes σ := by
  unfold Forest.join at sat
  dsimp only at sat
  split at sat
  · have same := raise_preserves f i
    have old : Fixed (f.raise i).nodes j := (raise_paths f i (.root b)).fixed
    exact (same.models _).mp (link_retains old (raised a) ((raise_types ..).trans right) sat)
  split at sat
  · exact link_retains b a right sat
  · exact link_retains a b left sat

private theorem union_retains {f g : Forest} {a : Fixed f.nodes i} {b : Fixed f.nodes j}
    (h : f.union i j a b = .ok g) (sat : Fits g.nodes σ) : Fits f.nodes σ := by
  unfold Forest.union at h
  split at h
  · cases h; exact sat
  dsimp only at h
  cases l : (cell f.nodes i).type <;> cases r : (cell f.nodes j).type <;> simp only [l, r] at h
  · cases h; exact join_retains a b l r sat
  · cases h; exact link_retains a b l sat
  · cases h; exact link_retains b a r sat
  · split at h <;> cases h; exact sat

private theorem assign_retains {f g : Forest} (a : Fixed f.nodes i) (h : f.assign i t = .ok g)
    (sat : Fits g.nodes σ) : Fits f.nodes σ := by
  unfold Forest.assign at h
  cases l : (cell f.nodes i).type <;> simp only [l] at h
  · cases h
    by_cases b : i < f.nodes.size
    · exact ((exact_fits f (f.setType i t) i (some t) (set_paths f i t) a l (fun j => set_types f i j t b)).mp sat).1
    · simpa [Forest.setType, Array.set!_eq_setIfInBounds, Array.setIfInBounds, b] using sat
  · split at h <;> cases h; exact sat

/-- Every model after solving an equation also satisfies the earlier
    forest. This direction holds independently of allocation bounds. -/
theorem Forest.solve_retains {f g : Forest} (h : f.solve e = .ok g) (sat : Fits g.nodes σ) : Fits f.nodes σ := by
  cases e with
  | equal i j =>
    let x := f.find i
    let y := x.forest.find j
    exact (x.preserves.models _).mp ((y.preserves.models _).mp (union_retains h sat))
  | exact i _ =>
    let x := f.find i
    exact (x.preserves.models _).mp (assign_retains x.fixed h sat)

theorem Store.solve_retains {s t : Store} (h : s.solve e = .ok t) (sat : Fits t.forest.nodes σ) :
    Fits s.forest.nodes σ := by
  unfold Store.solve at h
  cases eq : s.forest.solve e <;> rw [eq] at h <;> cases h
  exact Forest.solve_retains eq sat

end Vive.Surface.Elaboration.Unification
