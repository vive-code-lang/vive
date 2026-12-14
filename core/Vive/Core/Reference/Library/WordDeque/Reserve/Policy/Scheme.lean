-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Reserve.Policy.Model

/-! Relate the initial preflight, doubling loop and final allocation
    by the selected final capacity. The remaining number of growth
    rounds bounds the extra work. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Reserve
open Adapter

namespace Policy

inductive Mark where | additional | head | cap | len | need | trial | bigger | newHead | newCap
  deriving DecidableEq
abbrev Slot := Symbol Mark (Payload Mark Bool)
abbrev Frame := Structured Mark Bool
def lit (n : UInt64) : Slot := .word (.lit n)
def reg (n : Mark) : Slot := .word (.ref n)
def atom (k : Bool) : Slot := .object (.atom k)
def owner (k : Bool) : Slot := .object (.tuple [.atom k,.word (.ref (if k then .newHead else .head))])

def values (k : Phase) (x : Input α k) : Env Mark Bool :=
  let r := request k x
  let o := result r k.exact
  {scalar
    | .additional => r.a | .head => r.deq.head.toUInt64 | .cap => r.deq.cap.toUInt64 | .len => r.deq.len.toUInt64
    | .need => (need r).toUInt64 | .trial => (trial k x).toUInt64 | .bigger => (bigger (trial k x)).toUInt64
    | .newHead => o.deq.head.toUInt64 | .newCap => o.deq.cap.toUInt64
   object new := if new then o.deq.image.storage else r.deq.image.storage
   policy := r.policy
   memory m := if m = 0 then r.mem else o.mem}
abbrev env (k : Phase) := (World.structured (values (α:=α) k))
def public_ (e k : Bool) := #[owner k,reg .additional,lit (flag e)]
private def entering (e : Bool) :=
  #[owner false,reg .additional,lit (flag e),.vacant,.vacant,.vacant,.vacant,.vacant,.vacant]
private def mid (e : Bool) (n : Mark) :=
  #[.vacant,reg .additional,lit (flag e),reg n,atom false,reg .head,reg .len,reg .need,reg .cap]

private def roundPc := 9
private def issuePc := 14

def source : Phase → Flow.Site Frame Nat
  | .begin_ e _ => ⟨0,entering e,0⟩
  | .more _ => ⟨roundPc,mid false .trial,0⟩
  | .issue e _ => ⟨issuePc,mid e .trial,0⟩

def target : Phase → Flow.Target Frame Nat
  | .begin_ true .grow => .more ⟨issuePc,mid true .need,0⟩
  | .begin_ false .grow => .more ⟨roundPc,mid false .cap,0⟩
  | .begin_ e b => .done ⟨decide (b = .keep),public_ e false,0⟩
  | .more true => .more ⟨roundPc,mid false .bigger,0⟩
  | .more false => .more ⟨issuePc,mid false .trial,0⟩
  | .issue e b => .done ⟨b,public_ e true,1⟩

def outcome (r : Request α) (e : Bool) : Flow.End Slots Memory :=
  let o := result r e
  ⟨o.ok,params o.deq r.a e,o.mem⟩

def scheme : Flow.Scheme (Input α) Mark (Payload Mark Bool) where
  world := env
  site := source
  result k x := outcome (request k x) k.exact
  potential := budget
  target := target

private def phase (k : Phase) :=
  ∀ x : Input α k, scheme.invariant.progress ⟨k,x⟩ 0 ((target k).eval (env k x))

private theorem stay (h : b ≠ .grow) : phase (α:=α) (.begin_ e b) := by
  intro x
  have eq : result x.val e = Reserve.stay x.val (decide (b = .keep)) := by
    have ok : branch x.val = b := x.property
    rw [same _ _ (by rw [ok]; exact h),ok]
  have tag : target (.begin_ e b) = .done ⟨decide (b = .keep),public_ e false,0⟩ := by
    cases b <;> cases e <;> first | contradiction | rfl
  rw [tag]
  refine ⟨?_,by change 1 ≤ 67; decide⟩
  change outcome x.val e = _
  rw [outcome,eq]; rfl

private def state (pc : Nat) (e : Bool) (r : Request α) (n : UInt64) : Flow.Site Slots Memory :=
  ⟨pc,#[none,word r.a,word (flag e),word n,some r.deq.image.storage,word r.deq.head.toUInt64,
          word r.deq.len.toUInt64,word (need r).toUInt64,word r.deq.cap.toUInt64],r.mem⟩

private theorem render (pc : Nat) (e : Bool) (k : Phase) (x : Input α k) (u : Mark) :
    (Flow.Site.mk pc (mid e u) 0).eval (env k x) = state pc e (request k x) ((values k x).scalar u) := rfl

private theorem paired (pc : Nat) (e : Bool) (k l : Phase) (x : Input α k) (y : Input α l) (a b : Mark)
    (same : request k x = request l y) (width : (values k x).scalar a = (values l y).scalar b) :
    (Flow.Site.mk pc (mid e a) 0).eval (env k x) = (Flow.Site.mk pc (mid e b) 0).eval (env l y) := by
  rw [render,render,same,width]

private theorem init : phase (α:=α) (.begin_ e .grow) := by
  cases e
  · intro x
    let p := Probe.start (Growing.ofBranch x.val x.property)
    exact ⟨⟨_,test p⟩,rfl,rfl,
      paired roundPc false (.more (advance p)) (.begin_ false .grow) (test p) x .trial .cap rfl rfl,Nat.le_refl _⟩
  · intro x
    let g := Growing.ofBranch x.val x.property
    exact ⟨⟨_,ready true g⟩,rfl,rfl,
      paired issuePc true (.issue true (grant true g)) (.begin_ true .grow) (ready true g) x .trial .need rfl rfl,
      by change 1+1 ≤ 67; decide⟩

private theorem more : phase (α:=α) (.more b) := by
  cases b
  · intro x
    let p := x.val
    have h : ¬ p.level.more := of_decide_eq_false x.property
    refine ⟨⟨_,ready false p.g⟩,rfl,rfl,?_,?_⟩
    · exact paired issuePc false (.issue false (grant false p.g)) (.more false) (ready false p.g) x .trial .trial rfl
        (congrArg Nat.toUInt64 (p.taken h))
    · change 1+1 ≤ p.level.count+2; omega
  · intro x
    let p := x.val
    have h : p.level.more := of_decide_eq_true x.property
    let n := p.next h
    refine ⟨⟨_,test n⟩,rfl,rfl,paired roundPc false (.more (advance n)) (.more true) (test n) x .trial .bigger rfl rfl,?_⟩
    change 1+((p.level.next h).count+2) ≤ p.level.count+2
    have := p.level.next_count h; omega

private theorem allocated : phase (α:=α) (.issue e b) := by
  intro x
  have grant : (result x.val.r e).ok = b := x.property
  refine ⟨?_,Nat.le_refl _⟩
  change outcome x.val.r e = _
  unfold outcome; dsimp only
  rw [grant]; rfl

theorem sound : (scheme (α:=α)).sound := by
  intro k
  cases k with
  | begin_ e b =>
    by_cases h : b = .grow
    · subst b; exact init
    · exact stay h
  | more b => exact more
  | issue e b => exact allocated

end Policy

end Reserve

end Vive.Core.Reference.Library.WordDeque
