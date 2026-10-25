import Colang.Link

/-! A library can keep its entire capability on either side of a call or fork.
A genuine split still uses the library's own cut. The absent side can execute
control flow and other linked libraries while the owner remains parked. -/
namespace Colang.Frame

open Language

inductive Cut (C : Type) where
  | left
  | right
  | inner (cut : C)
  deriving DecidableEq, Repr

private def splitAt (split : C → A → Option (A × A)) : Cut C → Option A →
    Option (Option A × Option A)
  | .left, x => some (x, none)
  | .right, x => some (none, x)
  | .inner _, none => some (none, none)
  | .inner k, some x => (split k x).map fun (l,r) => (some l,some r)

private def joinAt (join : C → A → A → Option A) : Cut C → Option A → Option A →
    Option (Option A)
  | .left, x, none => some x
  | .right, none, x => some x
  | .inner _, none, none => some none
  | .inner k, some x, some y => (join k x y).map some
  | _, _, _ => none

private def arms (v : Option T × Option T) : Option (Option T) × Option (Option T) :=
  (v.1.map some,v.2.map some)

def rules (r : Rules T Op C) : Rules (Option T) Op (Cut C) where
  prim op t := t.bind fun t => (r.prim op t).map arms
  split := splitAt r.split
  join := joinAt r.join
  fits
    | none, none => true
    | some s, some t => r.fits s t
    | _, _ => false

private def effect : Effect X G → Effect (Option X) G
  | .wait => .wait
  | .next b x g => .next b (some x) g

def runtime (rt : Runtime X Op C E G) : Runtime (Option X) Op (Cut C) E G where
  prim op x g e := x.bind fun x => (rt.prim op x g e).map effect
  split := splitAt rt.split
  join := joinAt rt.join

inductive Rep (m : Model D T X C G) (g : G) : Option D → Option T → Option X → Prop where
  | empty : Rep m g none none none
  | held : m.rep d t x g → Rep m g (some d) (some t) (some x)

inductive Family (m : Model D T X C G) : Cut C → Option D → Option D → Option D → Prop where
  | left (d) : Family m .left d d none
  | right (d) : Family m .right d none d
  | empty (k) : Family m (.inner k) none none none
  | inner : m.family k d l r → Family m (.inner k) (some d) (some l) (some r)

private def acts (m : Model D T X C G) : Option D → G → G → Prop
  | none, g, h => g = h
  | some d, g, h => m.acts d g h

private def tolerates (m : Model D T X C G) : Option D → G → G → Prop
  | none, _, _ => True
  | some d, g, h => g = h ∨ m.tolerates d g h

def model (m : Model D T X C G) : Model (Option D) (Option T) (Option X) (Cut C) G where
  rep d t x g := Rep m g d t x
  world := m.world
  family := Family m
  acts := acts m
  tolerates := tolerates m

variable {r : Rules T Op C} {rt : Runtime X Op C E G} {m : Model D T X C G}

private theorem acts_refl (law : Laws r rt m) (d : Option D) (g : G) : acts m d g g := by
  cases d with
  | none => rfl
  | some d => exact law.refl d g

private theorem tolerates_refl (m : Model D T X C G) (d : Option D) (g : G) : tolerates m d g g := by
  cases d with
  | none => trivial
  | some => exact Or.inl rfl

private theorem pick_arms (v : Option T × Option T) (b : Bool) :
    pick (arms v) b = (pick v b).map some := by cases b <;> rfl

theorem laws (law : Laws r rt m) : Laws (rules r) (runtime rt) (model m) where
  widen := by
    intro d s t x g fit rep
    cases rep with
    | empty => cases t <;> first | exact .empty | contradiction
    | held valid => cases t <;> first | contradiction | exact .held (law.widen fit valid)
  refl := acts_refl law
  stable := by
    intro d t x g h env rep
    cases rep with
    | empty => exact .empty
    | held old =>
      rcases env with eq | tol
      · subst h; exact .held old
      · exact .held (law.stable tol old)
  descend := by
    intro k d l v g h fam env
    cases fam with
    | left => exact ⟨env,trivial⟩
    | right => exact ⟨trivial,env⟩
    | empty => exact ⟨trivial,trivial⟩
    | inner f =>
      rcases env with eq | tol
      · exact ⟨Or.inl eq, Or.inl eq⟩
      · have both := law.descend f tol
        exact ⟨Or.inr both.1, Or.inr both.2⟩
  left := by
    intro k d l v g h fam change
    cases fam with
    | left => exact ⟨change,trivial⟩
    | right d =>
      have eq : g = h := change
      subst h
      exact ⟨acts_refl law d g,tolerates_refl m d g⟩
    | empty => exact ⟨change,trivial⟩
    | inner f =>
      have both := law.left f change
      exact ⟨both.1,Or.inr both.2⟩
  right := by
    intro k d l v g h fam change
    cases fam with
    | right => exact ⟨change,trivial⟩
    | left d =>
      have eq : g = h := change
      subst h
      exact ⟨acts_refl law d g,tolerates_refl m d g⟩
    | empty => exact ⟨change,trivial⟩
    | inner f =>
      have both := law.right f change
      exact ⟨both.1,Or.inr both.2⟩
  primitive := by
    intro op t outs d x g e checked rep world
    cases rep with
    | empty => cases checked
    | @held d t x valid =>
      cases rule : r.prim op t with
      | none => simp [rules,rule] at checked
      | some source =>
        have eq : arms source = outs := by simpa [rules,rule] using checked
        subst outs
        rcases law.primitive (e := e) rule valid world with wait | ⟨b,y,h,u,raw,arm,ok,good,changed⟩
        · exact Or.inl (by simp [runtime,wait,effect])
        · exact Or.inr ⟨b,some y,h,some u,by simp [runtime,raw,effect],by simp [pick_arms,arm],
            .held ok,good,changed⟩
  partition := by
    intro k d t l v x g checked rep world
    cases k with
    | left => cases checked; exact ⟨x,none,d,none,rfl,.left d,rep,.empty⟩
    | right => cases checked; exact ⟨none,x,none,d,rfl,.right d,.empty,rep⟩
    | inner k =>
      cases rep with
      | empty => cases checked; exact ⟨none,none,none,none,rfl,.empty k,.empty,.empty⟩
      | @held d t x valid =>
        cases so : r.split k t with
        | none => simp [rules,splitAt,so] at checked
        | some pair =>
          obtain ⟨lt,rt'⟩ := pair
          obtain ⟨lEq,rEq⟩ : some lt = l ∧ some rt' = v := by simpa [rules,splitAt,so] using checked
          subst l; subst v
          obtain ⟨a,b,ld,rd,raw,f,al,ar⟩ := law.partition so valid world
          exact ⟨some a,some b,some ld,some rd,by simp [runtime,splitAt,raw],.inner f,.held al,.held ar⟩
  recombine := by
    intro k d a b l v t x y g checked fam left right world
    cases fam with
    | left => cases right; cases checked; exact ⟨x,rfl,left⟩
    | right => cases left; cases checked; exact ⟨y,rfl,right⟩
    | empty => cases left; cases right; cases checked; exact ⟨none,rfl,.empty⟩
    | @inner k d ld rd fam =>
      cases left with
      | @held _ l x left =>
        cases right with
        | @held _ v y right =>
          cases j : r.join k l v with
          | none => simp [rules,joinAt,j] at checked
          | some u =>
            have eq : some u = t := by simpa [rules,joinAt,j] using checked
            subst t
            obtain ⟨z,raw,rep⟩ := law.recombine j fam left right world
            exact ⟨some z,by simp [runtime,joinAt,raw],.held rep⟩

/-- An absent territory can follow any accepted control path while its owner is
parked in a caller or sibling. Even nested calls and forks leave this global unchanged. -/
theorem absent_step (law : Laws r rt m) (ok : check (rules r) p = true)
    (typed : Typed (rules r) (model m) p none g outs s) (world : m.world g)
    (ran : step (runtime rt) (erase p) e s g = some (t,h)) : g = h :=
  step_acts (laws law) ok typed world ran

/-- A parked capability may have pending obligations. Returning an occupied
    frame on the wrong side is rejected both by the checker and by the raw join. -/
theorem occupied_frame (r : Rules T Op C) (rt : Runtime X Op C E G)
    (t : Option T) (u : T) (x : Option X) (y : X) :
    (rules r).join .left t (some u) = none ∧ (rules r).join .right (some u) t = none ∧
    (runtime rt).join .left x (some y) = none ∧ (runtime rt).join .right (some y) x = none := by
  cases t <;> cases x <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- Every finite schedule of a linked helper leaves the parked library's
    global unchanged. The other library can execute primitives and update its
    own global, including inside recursive calls or independently scheduled forks. -/
theorem linked_absence (a : Laws r rt m) {r' : Rules U B K} {rt' : Runtime Y B K F W}
    {m' : Model H U Y K W} (b : Laws r' rt' m')
    (ok : check (Link.rules (rules r) r') p = true)
    (typed : Typed (Link.rules (rules r) r') (Link.model (model m) m') p (none,side) g outs s)
    (world : (Link.model (model m) m').world g)
    (ran : run (Link.runtime (runtime rt) rt') (erase p) s g es = some (t,h)) : g.1 = h.1 := by
  have linked := Link.laws (laws a) b
  induction es generalizing g s with
  | nil => cases ran; rfl
  | cons e es ih =>
    obtain ⟨u,j,one,ty,good⟩ := prefixes linked ok typed world [e]
    cases raw : step (Link.runtime (runtime rt) rt') (erase p) e s g with
    | none => simp [run,raw] at one
    | some pair =>
      obtain ⟨s',g'⟩ := pair
      obtain ⟨rfl,rfl⟩ : s' = u ∧ g' = j := by simpa [run,raw] using one
      have held : g.1 = g'.1 := (step_acts linked ok typed world raw).1
      exact held.trans (ih ty good (by simpa [run,raw] using ran))

end Colang.Frame
