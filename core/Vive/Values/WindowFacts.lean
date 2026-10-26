import Vive.Values.IR
import Vive.Optimize.Flow

namespace Vive.Values.Window

/-- The scalar projection of a frame and the current length of one span. -/
structure State where
  word : Nat → UInt64
  length : Nat

def State.arg (x : State) : Arg → UInt64
  | .lit w => w
  | .reg i => x.word i

structure Config where
  span : Nat
  base : Nat
  count : Nat
  probe : Nat
  header : Nat
  slots : Nat

/-- Roles refer to a single mathematical window picked at the last header.
    Its origin and size are witnesses, independent of subsequent writes. -/
inductive Role where
  | unknown | zero | length | base | count | half | upper | remaining
  deriving DecidableEq, Inhabited

def Role.holds (b n len w : Nat) : Role → Prop
  | .unknown => True
  | .zero => w = 0
  | .length => w ≤ len
  | .base => w = b
  | .count => w = n
  | .half => w = n / 2
  | .upper => w ≤ b + n / 2
  | .remaining => w ≤ n - n / 2

structure Facts where
  tags : Array Role
  positive : Bool := false
  deriving DecidableEq, Inhabited

def Fits (f : Facts) (x : State) (b n : Nat) :=
  b + n ≤ x.length ∧ (f.positive = true → 0 < n) ∧
    ∀ {j : Nat} {t : Role}, f.tags[j]? = some t → t.holds b n x.length (x.word j).toNat

def Valid (f : Facts) (x : State) := ∃ b n, Fits f x b n

def empty (slots : Nat) : Facts := ⟨Array.replicate slots .unknown,false⟩

theorem empty_sound : Valid (empty slots) x := by
  refine ⟨0,0,Nat.zero_le _,by simp [empty],?_⟩
  intro j t hit
  simp [empty, Array.getElem?_replicate] at hit
  exact hit.2 ▸ trivial

def role (f : Facts) : Arg → Role
  | .lit w => if w = 0 then .zero else .unknown
  | .reg i => f.tags[i]?.getD .unknown

theorem role_sound (fit : Fits f x b n) (a : Arg) :
    (role f a).holds b n x.length (x.arg a).toNat := by
  cases a with
  | lit w => by_cases h : w = 0 <;> simp [role, State.arg, h, Role.holds]
  | reg i =>
    cases h : f.tags[i]? with
    | none => simp [role,h,Role.holds]
    | some t => simpa [role,h,State.arg] using fit.2.2 h

def join (l r : Facts) : Facts :=
  ⟨l.tags.zipWith (fun a b => if a = b then b else .unknown) r.tags, l.positive && r.positive⟩

theorem join_right (valid : Valid r x) : Valid (join l r) x := by
  obtain ⟨b,n,fit⟩ := valid
  refine ⟨b,n,fit.1,fun h => fit.2.1 (Bool.and_eq_true_iff.mp h).2,?_⟩
  intro j t cell
  obtain ⟨a,c,_,right,rfl⟩ := Array.getElem?_zipWith_eq_some.mp cell
  split
  · exact fit.2.2 right
  · trivial

/-- Crossing into the header starts a new window. Each incoming edge must
    independently prove that the current base and count fit the span. -/
private def covered : Role → Role → Bool
  | .zero,.length | .base,.count | .base,.remaining | .upper,.remaining => true
  | _,_ => false

private theorem covered_sound {s t : Role} (a : s.holds b n len v) (c : t.holds b n len w)
    (fits : b + n ≤ len) (allowed : covered s t = true) : v + w ≤ len := by
  cases s <;> cases t <;> simp_all [covered,Role.holds] <;> omega

def Config.rebase (p : Config) (f : Facts) : Facts :=
  if covered (role f (.reg p.base)) (role f (.reg p.count)) then
    ⟨f.tags.mapIdx (fun j _ => if j = p.base then .base else if j = p.count then .count else .unknown),false⟩
  else empty p.slots

theorem Config.rebase_sound (p : Config) (valid : Valid f x) : Valid (p.rebase f) x := by
  obtain ⟨b,n,fit⟩ := valid
  unfold rebase
  split
  · refine ⟨(x.word p.base).toNat,(x.word p.count).toNat,
      covered_sound (role_sound fit (.reg p.base)) (role_sound fit (.reg p.count)) fit.1 (by assumption),by simp,?_⟩
    intro j t hit
    simp only [Array.getElem?_mapIdx] at hit
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp hit
    by_cases hb : j = p.base <;> by_cases hn : j = p.count <;> simp_all [Role.holds]
  · exact empty_sound

end Vive.Values.Window
