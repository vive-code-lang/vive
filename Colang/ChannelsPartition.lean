import Colang.ChannelsCore

namespace Colang.Channels

open Channel (Rights Side Queue)

private theorem borrow_frame {parent child : Domain} (borrowed : child.borrowed = true) (writes : Acts child g h) :
    Acts parent g h ∧ Tolerates child g h := by
  have same (s : Side) := writes s (by cases s <;> simp [closeRights, borrowed, Rights.has])
  exact ⟨fun s _ => same s, fun s _ => same s⟩

private theorem frame_descend (capacity : Nat) (fam : Family k d l r) (respect : Tolerates d g h) :
    Tolerates l g h ∧ Tolerates r g h := by
  cases k with
  | ends mask =>
    obtain ⟨_, rfl, rfl⟩ := fam
    exact (Channel.laws .word capacity).descend (k := mask) (d := d.rights)
      (g := shell g) (h := shell h) ⟨rfl, rfl⟩ respect
  | shareTx | reborrowTx =>
    obtain ⟨_, _, rfl, rfl⟩ := fam
    exact ⟨respect, respect⟩

private theorem frame_left (capacity : Nat) (fam : Family k d l r) (writes : Acts l g h) :
    Acts d g h ∧ Tolerates r g h := by
  cases k with
  | ends mask =>
    obtain ⟨owned, rfl, rfl⟩ := fam
    have ⟨acts, other⟩ := (Channel.laws .word capacity).left (k := mask) (d := d.rights)
      (g := shell g) (h := shell h) ⟨rfl, rfl⟩ writes
    exact ⟨by simpa [Acts, closeRights, owned] using acts, other⟩
  | shareTx =>
    obtain ⟨_, _, rfl, rfl⟩ := fam
    exact borrow_frame rfl writes
  | reborrowTx =>
    obtain ⟨borrowed, _, rfl, rfl⟩ := fam
    exact borrow_frame borrowed writes

private theorem frame_right (capacity : Nat) (fam : Family k d l r) (writes : Acts r g h) :
    Acts d g h ∧ Tolerates l g h := by
  cases k with
  | ends mask =>
    obtain ⟨owned, rfl, rfl⟩ := fam
    have ⟨acts, other⟩ := (Channel.laws .word capacity).right (k := mask) (d := d.rights)
      (g := shell g) (h := shell h) ⟨rfl, rfl⟩ writes
    exact ⟨by simpa [Acts, closeRights, owned] using acts, other⟩
  | shareTx =>
    obtain ⟨_, _, rfl, rfl⟩ := fam
    exact borrow_frame rfl writes
  | reborrowTx =>
    obtain ⟨borrowed, _, rfl, rfl⟩ := fam
    exact borrow_frame borrowed writes

private theorem channel_split (cap : Nat) {d t : Rights} {x : Channel.Local} {g : Queue}
    (fit : Channel.Fits .word d t x g) (good : Channel.Valid .word cap g) (mask : Rights) :
    Channel.Fits .word (d.left mask) (t.left mask) {x with owned := x.owned.left mask} g ∧
    Channel.Fits .word (d.right mask) (t.right mask) {x with owned := x.owned.right mask} g := by
  obtain ⟨l,r,dl,dr,raw,dom,lf,rf⟩ := (Channel.laws .word cap).partition
    (k := mask) (d := d) (t := t) (l := t.left mask) (v := t.right mask) rfl fit good
  obtain ⟨rfl, rfl⟩ : {x with owned := x.owned.left mask} = l ∧ {x with owned := x.owned.right mask} = r := by
    simpa [Channel.runtime] using raw
  obtain ⟨rfl, rfl⟩ := dom
  exact ⟨lf, rf⟩

private theorem channel_join (cap : Nat) {d mask l r : Rights} {x y : Channel.Local} {g : Queue}
    (lf : Channel.Fits .word (d.left mask) l x g) (rf : Channel.Fits .word (d.right mask) r y g)
    (good : Channel.Valid .word cap g) :
    Channel.Fits .word d (l.union r) {y with owned := x.owned.union y.owned} g := by
  obtain ⟨z, raw, fit⟩ := (Channel.laws .word cap).recombine
    (k := mask) (d := d) (t := l.union r) (l := l) (v := r) rfl ⟨rfl, rfl⟩ lf rf good
  obtain rfl : {y with owned := x.owned.union y.owned} = z := by simpa [Channel.runtime] using raw
  exact fit

private theorem shell_valid (p : Pool) (cap : Nat) : Channel.Valid .word cap (shell p) := by
  constructor <;> simp [shell]

private theorem split_sound {cap : Nat} {k : Cut} {d : Domain} {t l r : Ty} {x : Local} {p : Pool}
    (cut : rules.split k t = some (l, r)) (fit : Fits d t x p) :
    ∃ y z a b, (runtime cap).split k x = some (y,z) ∧ Family k d a b ∧
      Fits a l y p ∧ Fits b r z p := by
  cases k with
  | ends mask =>
    cases t with
    | borrowedTx => cases cut
    | owned s =>
      obtain ⟨rfl,rfl⟩ : Ty.owned (s.left mask) = l ∧ Ty.owned (s.right mask) = r :=
        by simpa [rules] using cut
      have ⟨lf,rf⟩ := channel_split cap fit.2 (shell_valid p cap) mask
      exact ⟨_, _, ⟨d.rights.left mask,false⟩, ⟨d.rights.right mask,false⟩, rfl,
        ⟨fit.1,rfl,rfl⟩, ⟨rfl,lf⟩, ⟨rfl,rf⟩⟩
  | shareTx =>
    cases t with
    | borrowedTx => cases cut
    | owned s =>
      by_cases sender : s = .sender
      · subst s
        obtain ⟨rfl,rfl⟩ : Ty.borrowedTx = l ∧ Ty.borrowedTx = r := by simpa [rules] using cut
        have tx : d.rights.tx = true := fit.2.subset .tx rfl
        exact ⟨x, x, {d with borrowed := true}, {d with borrowed := true}, rfl,
          ⟨fit.1,tx,rfl,rfl⟩, ⟨rfl,fit.2⟩, ⟨rfl,fit.2⟩⟩
      · simp [rules, sender] at cut
  | reborrowTx =>
    cases t with
    | owned _ => cases cut
    | borrowedTx =>
      obtain ⟨rfl, rfl⟩ : Ty.borrowedTx = l ∧ Ty.borrowedTx = r := by simpa [rules] using cut
      exact ⟨x, x, d, d, rfl, ⟨fit.1, fit.2.subset .tx rfl, rfl, rfl⟩, fit, fit⟩

private theorem join_sound {cap : Nat} {k : Cut} {d a b : Domain} {l r t : Ty} {x y : Local} {p : Pool}
    (joined : rules.join k l r = some t) (family : Family k d a b)
    (lf : Fits a l x p) (rf : Fits b r y p) :
    ∃ z, (runtime cap).join k x y = some z ∧ Fits d t z p := by
  cases k with
  | ends mask =>
    obtain ⟨owned, rfl, rfl⟩ := family
    cases l <;> cases r <;> simp [rules] at joined
    obtain rfl := joined
    exact ⟨_, rfl, owned, channel_join cap lf.2 rf.2 (shell_valid p cap)⟩
  | shareTx =>
    obtain ⟨owned, _, rfl, rfl⟩ := family
    cases l <;> cases r <;> simp [rules] at joined
    obtain rfl := joined
    exact ⟨y, rfl, owned, rf.2⟩
  | reborrowTx =>
    obtain ⟨_, _, rfl, rfl⟩ := family
    cases l <;> cases r <;> simp [rules] at joined
    obtain rfl := joined
    exact ⟨y, rfl, rf⟩

/-- The endpoint checker transfers ordinary ownership and can lend a sender to two
    child calls or tasks. Borrowers can enqueue or lend to further children. The
    owner regains close authority after its entire subtree rejoins. -/
theorem structural (capacity origin : Nat) (prim : PrimitiveLaw capacity origin) :
    Language.Laws rules (runtime capacity) (model capacity origin) where
  widen := by
    intro d s t x p le fit
    obtain rfl : s = t := by simpa [rules] using le
    exact fit
  refl := fun _ _ _ _ => rfl
  stable := fun tol fit => ⟨fit.1, (Channel.laws .word capacity).stable tol fit.2⟩
  descend := frame_descend capacity
  left := frame_left capacity
  right := frame_right capacity
  primitive := prim
  partition := fun cut fit _ => split_sound cut fit
  recombine := fun joined fam lf rf _ => join_sound joined fam lf rf

end Colang.Channels
