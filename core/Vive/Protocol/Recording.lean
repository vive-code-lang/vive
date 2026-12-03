-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Protocol.Settlement
import Vive.Protocol.Projection

/-! Track a service's transaction from its initial grant. The owner
    agrees with the recorded request history. An inactive frame tolerates
    the changes made by the current owner. -/
namespace Vive.Interface.Settlement

open ProtocolLibrary (Global Ty)

abbrev Cursor := Option Session

def Cursor.advance (before : Cursor) (event : Option Request) : Cursor :=
  before.bind fun s => match event with
    | none => some s
    | some req => s.next? req

@[simp] theorem Cursor.silent (s : Cursor) : s.advance none = s := by cases s <;> rfl
@[simp] theorem Cursor.poll (s : Cursor) : s.advance (some (.poll b)) = s := by
  cases s <;> simp [advance]

/-- A request preserves the validity of the tracked history. Only
    a frame holding the transaction can move it into a new phase. -/
structure Permits (d : Option Bool) (c : Cursor) (e : Option Request) : Prop where
  present : (c.advance e).isSome = c.isSome
  stationary : d ≠ some true → c.advance e = c

theorem Permits.silent : Permits d c none := ⟨by simp, fun _ => by simp⟩

theorem Permits.poll : Permits d c (some (.poll b)) := ⟨by simp, fun _ => by simp⟩

variable {id : Nat}

/-- The caller's phase has a witness while the transaction is owned.
    The store records delivery and receipts, including uncertain delivery. -/
def Records (id : Nat) (c : Cursor) (d : Option Bool) (t : Option Ty) (g : Global) : Prop :=
  ∀ s ∈ c, d = some true → t = some s.ty ∧ g = s.store id

theorem Records.disabled : Records id none d t g := by simp [Records]

theorem Records.absent (absent : d ≠ some true) : Records id c d t g := by
  intro _ _ h; contradiction

theorem Records.widen (initial : Records id c d t g) (fit : (Frame.rules ProtocolLibrary.rules).fits t u) :
    Records id c d u g := by
  have eq : t = u := by cases t <;> cases u <;> simp_all [Frame.rules,ProtocolLibrary.rules]
  subst u
  exact initial

def Allows (d : Option Bool) (before after : Cursor) := d = some true → after = before

theorem Records.stable (initial : Records id c d t g) (allow : Allows d c f)
    (ok : (Frame.model (ProtocolLibrary.model id)).tolerates d g h) : Records id f d t h := by
  intro s here owns
  rw [allow owns] at here
  rw [owns] at ok
  have eq : g = h := ok.elim (·) (· rfl)
  exact eq ▸ initial s here owns

theorem Records.split (initial : Records id c d t g)
    (cut : (Frame.rules ProtocolLibrary.rules).split k t = some (u,v))
    (fam : Frame.Family (ProtocolLibrary.model id) k d l r) :
    Records id c l u g ∧ Records id c r v g := by
  cases fam with
  | left => cases cut; exact ⟨initial,.absent (by simp)⟩
  | right => cases cut; exact ⟨.absent (by simp),initial⟩
  | empty => exact ⟨.absent (by simp),.absent (by simp)⟩
  | inner both =>
    obtain ⟨rfl,rfl⟩ := both
    cases t <;> cases cut <;> exact ⟨initial,.absent (by simp)⟩

theorem Records.join (left : Records id c l u g) (right : Records id c r v g)
    (cut : (Frame.rules ProtocolLibrary.rules).join k u v = some t)
    (fam : Frame.Family (ProtocolLibrary.model id) k d l r) : Records id c d t g := by
  cases fam with
  | left => cases v <;> cases cut; exact left
  | right => cases u <;> cases cut; exact right
  | empty => exact .absent (by simp)
  | inner both =>
    obtain ⟨rfl,rfl⟩ := both
    cases u <;> cases v
    case some.some a b => cases b <;> cases cut; exact left
    all_goals cases cut
    exact left

abbrev Partition := Frame.Family (ProtocolLibrary.model id)

theorem Permits.left (ok : Permits l c e) (fam : @Partition id k d l r) :
    Permits d c e ∧ Allows r c (c.advance e) := by
  cases fam with
  | left | empty => exact ⟨ok,by simp [Allows]⟩
  | right =>
    have same := ok.stationary (by simp)
    exact ⟨⟨ok.present,fun _ => same⟩,fun _ => same⟩
  | inner both => obtain ⟨rfl,rfl⟩ := both; exact ⟨ok,by simp [Allows]⟩

theorem Permits.right (ok : Permits r c e) (fam : @Partition id k d l r) :
    Permits d c e ∧ Allows l c (c.advance e) := by
  cases fam with
  | right | empty => exact ⟨ok,by simp [Allows]⟩
  | left =>
    have same := ok.stationary (by simp)
    exact ⟨⟨ok.present,fun _ => same⟩,fun _ => same⟩
  | inner both =>
    obtain ⟨rfl,rfl⟩ := both
    have same := ok.stationary (by simp)
    exact ⟨⟨ok.present,fun _ => same⟩,fun _ => same⟩

theorem Allows.split (safe : Allows d w f) (fam : @Partition id k d l r) :
    Allows l w f ∧ Allows r w f := by
  cases fam with
  | left | empty => exact ⟨safe,by simp [Allows]⟩
  | right => exact ⟨by simp [Allows],safe⟩
  | inner both => obtain ⟨rfl,rfl⟩ := both; exact ⟨safe,by simp [Allows]⟩

theorem Records.effect (initial : Records id c d t g)
    (fit : Frame.Rep (ProtocolLibrary.model id) g d t x)
    (permit : (Frame.rules ProtocolLibrary.rules).prim op t = some arms)
    (branch : Language.pick arms b = some u)
    (ran : (Frame.runtime ProtocolLibrary.runtime).prim op x g e = some (.next b y h)) :
    Permits d c (request op e) ∧ Records id (c.advance (request op e)) d u h := by
  cases c with
  | none => exact ⟨⟨rfl,fun _ => rfl⟩,.disabled⟩
  | some s =>
    cases fit with
    | empty => cases permit
    | @held owns ty v fit =>
      obtain ⟨opts,after,_,check,taken,rfl,exec⟩ := Frame.taken permit branch ran
      cases owns with
      | false =>
        have tyEmpty : ty = .empty := by
          cases ty with
          | empty => rfl
          | live | settled => exact False.elim (Bool.noConfusion fit.1)
        subst ty
        cases op <;> cases check
        exact ⟨.poll,.absent (by simp)⟩
      | true =>
        obtain ⟨same,rfl⟩ := initial s (by simp) rfl
        cases same
        obtain ⟨req,f,evt,next,rfl,rfl⟩ := s.advance fit check taken exec
        have eq : Cursor.advance (some s) (request op e) = some f := by simp [Cursor.advance,evt,next]
        refine ⟨⟨by rw [eq]; rfl,by simp⟩,?_⟩
        rw [eq]
        simp [Records]

end Vive.Interface.Settlement
