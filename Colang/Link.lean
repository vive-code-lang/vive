import Colang.Language

/-!
Two independently verified primitive families can inhabit the same recursive,
forking source program. An operation acts on its own state. Its sibling state
is framed through both result arms. A partition describes where *each* family
puts its portion of the local state at fork or procedure entry.
-/
namespace Colang.Link

open Language

variable {T A C X E D G U B K Y F H W : Type}

/-- The two result arms independently retain or rule out reachability. -/
private def frame (pack : α → β) (arms : Option α × Option α) : Option β × Option β :=
  (arms.1.map pack, arms.2.map pack)

/-- Split each component, then group states by side of the split. -/
private def splitBoth (sa : Option (α × α)) (sb : Option (β × β)) :
    Option ((α × β) × (α × β)) := do
  let (al, ar) ← sa
  let (bl, br) ← sb
  return ((al, bl), (ar, br))

private def joinBoth (ja : Option α) (jb : Option β) : Option (α × β) := do
  return (← ja, ← jb)

def rules (a : Rules T A C) (b : Rules U B K) : Rules (T × U) (Sum A B) (C × K) where
  prim
    | .inl op, (t, u) => (a.prim op t).map (frame (·, u))
    | .inr op, (t, u) => (b.prim op u).map (frame (t, ·))
  split cut s := splitBoth (a.split cut.1 s.1) (b.split cut.2 s.2)
  join cut l r := joinBoth (a.join cut.1 l.1 r.1) (b.join cut.2 l.2 r.2)
  fits s t := a.fits s.1 t.1 && b.fits s.2 t.2

private def frameEffect (packLocal : α → β) (packGlobal : γ → δ) : Effect α γ → Effect β δ
  | .wait => .wait
  | .next arm x g => .next arm (packLocal x) (packGlobal g)

def runtime (a : Runtime X A C E G) (b : Runtime Y B K F W) :
    Runtime (X × Y) (Sum A B) (C × K) (E × F) (G × W) where
  prim
    | .inl op, (x, y), (g, w), (e, _) => (a.prim op x g e).map (frameEffect (·, y) (·, w))
    | .inr op, (x, y), (g, w), (_, f) => (b.prim op y w f).map (frameEffect (x, ·) (g, ·))
  split cut s := splitBoth (a.split cut.1 s.1) (b.split cut.2 s.2)
  join cut l r := joinBoth (a.join cut.1 l.1 r.1) (b.join cut.2 l.2 r.2)

def model (a : Model D T X C G) (b : Model H U Y K W) :
    Model (D × H) (T × U) (X × Y) (C × K) (G × W) where
  rep d t x g := a.rep d.1 t.1 x.1 g.1 ∧ b.rep d.2 t.2 x.2 g.2
  world g := a.world g.1 ∧ b.world g.2
  family c parent l r := a.family c.1 parent.1 l.1 r.1 ∧ b.family c.2 parent.2 l.2 r.2
  acts d g g' := a.acts d.1 g.1 g'.1 ∧ b.acts d.2 g.2 g'.2
  tolerates d g g' := a.tolerates d.1 g.1 g'.1 ∧ b.tolerates d.2 g.2 g'.2

private theorem frame_pick (f : α → β) (arms : Option α × Option α) (b : Bool) :
    pick (frame f arms) b = (pick arms b).map f := by cases b <;> rfl

private theorem split_spec {sa : Option (α × α)} {sb : Option (β × β)} {l r : α × β}
    (h : splitBoth sa sb = some (l, r)) :
    sa = some (l.1, r.1) ∧ sb = some (l.2, r.2) := by
  cases sa with
  | none => cases h
  | some sa =>
    cases sb with
    | none => cases h
    | some sb => cases h; exact ⟨rfl, rfl⟩

private theorem join_spec {sa : Option α} {sb : Option β} {t : α × β}
    (h : joinBoth sa sb = some t) : sa = some t.1 ∧ sb = some t.2 := by
  cases sa <;> cases sb <;> cases h
  exact ⟨rfl, rfl⟩

variable {a : Rules T A C} {ar : Runtime X A C E G} {am : Model D T X C G}
variable {b : Rules U B K} {br : Runtime Y B K F W} {bm : Model H U Y K W}

/-- The only obligations discharged by a link are frames, partitions and
    interference. Each component has already proved its own raw implementation. -/
theorem laws (al : Laws a ar am) (bl : Laws b br bm) :
    Laws (rules a b) (runtime ar br) (model am bm) where
  widen := by
    intro d s t x g fit rep
    have ok := Bool.and_eq_true_iff.mp fit
    exact ⟨al.widen ok.1 rep.1, bl.widen ok.2 rep.2⟩
  refl := fun d g => ⟨al.refl _ _, bl.refl _ _⟩
  stable := fun tol rep => ⟨al.stable tol.1 rep.1, bl.stable tol.2 rep.2⟩
  descend := by
    intro k d l r g h fam tol
    have v := al.descend fam.1 tol.1
    have w := bl.descend fam.2 tol.2
    exact ⟨⟨v.1, w.1⟩, ⟨v.2, w.2⟩⟩
  left := by
    intro k d l r g h fam act
    have v := al.left fam.1 act.1
    have w := bl.left fam.2 act.2
    exact ⟨⟨v.1, w.1⟩, ⟨v.2, w.2⟩⟩
  right := by
    intro k d l r g h fam act
    have v := al.right fam.1 act.1
    have w := bl.right fam.2 act.2
    exact ⟨⟨v.1, w.1⟩, ⟨v.2, w.2⟩⟩
  primitive := by
    intro op ⟨ta,tb⟩ outs ⟨da,db⟩ ⟨x,y⟩ ⟨g,w⟩ ⟨e,f⟩ rule rep world
    cases op with
    | inl op =>
      cases ha : a.prim op ta with
      | none => simp [rules, ha] at rule
      | some arms =>
        have eq : frame (·,tb) arms = outs := by simpa [rules, ha] using rule
        subst outs
        rcases al.primitive (e := e) ha rep.1 world.1 with wait | ⟨q,x',g',u,hr,arm,ok,valid,own⟩
        · exact Or.inl (by simp [runtime, frameEffect, wait])
        · exact Or.inr ⟨q, (x',y), (g',w), (u,tb), by simp [runtime, frameEffect, hr],
            by simp [frame_pick, arm], ⟨ok, rep.2⟩, ⟨valid, world.2⟩, ⟨own, bl.refl db w⟩⟩
    | inr op =>
      cases hb : b.prim op tb with
      | none => simp [rules, hb] at rule
      | some arms =>
        have eq : frame (ta,·) arms = outs := by simpa [rules, hb] using rule
        subst outs
        rcases bl.primitive (e := f) hb rep.2 world.2 with wait | ⟨q,y',w',u,hr,arm,ok,valid,own⟩
        · exact Or.inl (by simp [runtime, frameEffect, wait])
        · exact Or.inr ⟨q, (x,y'), (g,w'), (ta,u), by simp [runtime, frameEffect, hr],
            by simp [frame_pick, arm], ⟨rep.1, ok⟩, ⟨world.1, valid⟩, ⟨al.refl da g, own⟩⟩
  partition := by
    intro k d t l r x g split rep world
    have s := split_spec split
    obtain ⟨la,ra,da,ea,rawa,fama,repla,repra⟩ := al.partition s.1 rep.1 world.1
    obtain ⟨lb,rb,db,eb,rawb,famb,replb,reprb⟩ := bl.partition s.2 rep.2 world.2
    exact ⟨(la,lb), (ra,rb), (da,db), (ea,eb), by simp [runtime, splitBoth, rawa, rawb],
      ⟨fama,famb⟩, ⟨repla,replb⟩, ⟨repra,reprb⟩⟩
  recombine := by
    intro k d l r t u v x y g join fam rl rr world
    have j := join_spec join
    obtain ⟨xa,ha,pa⟩ := al.recombine j.1 fam.1 rl.1 rr.1 world.1
    obtain ⟨xb,hb,pb⟩ := bl.recombine j.2 fam.2 rl.2 rr.2 world.2
    exact ⟨(xa,xb), by simp [runtime, joinBoth, ha, hb], ⟨pa,pb⟩⟩

/-- A checked arm keeps the other library's type unchanged. Raw effects below
    frame the other library's local and shared state in exactly the same way. -/
theorem left_arm {op : A} (arm : a.prim op t = some arms) (u : U) (q : Bool) :
    ((rules a b).prim (.inl op) (t,u)).bind (pick · q) =
    (pick arms q).map (·,u) := by simp [rules, arm, frame_pick]

theorem right_arm {op : B} (arm : b.prim op u = some arms) (t : T) (q : Bool) :
    ((rules a b).prim (.inr op) (t,u)).bind (pick · q) =
    (pick arms q).map (t,·) := by simp [rules, arm, frame_pick]

theorem left_effect {op : A} (y : Y) (w : W) (f : F) :
    (runtime ar br).prim (.inl op) (x,y) (g,w) (e,f) =
    (ar.prim op x g e).map (fun outcome => match outcome with
      | .wait => .wait | .next q x' g' => .next q (x',y) (g',w)) := rfl

theorem right_effect {op : B} (x : X) (g : G) (e : E) :
    (runtime ar br).prim (.inr op) (x,y) (g,w) (e,f) =
    (br.prim op y w f).map (fun outcome => match outcome with
      | .wait => .wait | .next q y' w' => .next q (x,y') (g,w')) := rfl

end Colang.Link
