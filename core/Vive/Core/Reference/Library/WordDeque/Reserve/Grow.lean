-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Reserve.Reallocate.Reader
import Vive.Core.Reference.Library.WordDeque.Reserve.Next

/-! Single-element growth performs one saturated doubling, then
    uses the same checked reallocation as relative reservation. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Reserve
open Adapter

def increase (r : Request α) := bigger r.deq.cap
def grow (r : Request α) := if r.deq.cap < top then resultAt r (increase r) false else stay r false
def full (r : Request α) := decide (r.deq.cap ≤ r.deq.len)
def room (r : Request α) := if full r then grow r else stay r true

theorem growth (r : Request α) (lt : r.deq.cap < top) : r.deq.Growth (increase r) :=
  ⟨r.valid,increases lt,below _⟩
theorem grow_preserves (r : Request α) : Preserves r (grow r) := by
  unfold grow; split
  · rename_i h; exact preserves_at _ (growth r h) false
  · exact kept ..
theorem retained (r : Request α) : Preserves r (room r) := by
  unfold room; split
  · exact grow_preserves r
  · exact kept ..
theorem same_len (r : Request α) : (room r).deq.len = r.deq.len := congrArg List.length (retained r).items

theorem spare (r : Request α) (ok : (room r).ok) : (room r).deq.len < (room r).deq.cap := by
  rw [same_len]
  by_cases h : full r
  · by_cases size : r.deq.cap < top
    · have grant : (issue r (increase r)).1 = true := by simpa [room,grow,h,size] using ok
      rw [room,if_pos h,grow,if_pos size,yes grant]
      exact Nat.lt_of_le_of_lt r.valid.bound (increases size)
    · simp [room,grow,h,size,stay] at ok
  · rw [room,if_neg h]
    have lt : r.deq.len < r.deq.cap := by simpa [full] using h
    exact lt

namespace Grow
def args (v : Ring α) := #[some v.image.storage,word v.head.toUInt64,word v.cap.toUInt64]
def spec (r : Request α) : Call :=
  let o := grow r
  ⟨args r.deq,r.mem,r.policy,0,o.ok,args o.deq,o.mem⟩
abbrev Certificate (p : Checked) (q : CheckedProc) (α : Type := UInt64) [Resident α] := Implementation (spec (α:=α)) p q

private def label (r : Request α) := (Next.possible r.deq.cap,(grow r).ok)
private abbrev Input (α : Type) [Resident α] := Sample (label (α:=α))

private inductive Mark where | head | cap | next | newHead | newCap
  deriving DecidableEq
private abbrev Frame := Template Mark Bool
private def reg (n : Mark) : Symbol Mark Bool := .word (.ref n)
private def env (x : Input α s) : Env Mark Bool where
  scalar
    | .head => x.val.deq.head.toUInt64 | .cap => x.val.deq.cap.toUInt64
    | .next => (increase x.val).toUInt64
    | .newHead => (grow x.val).deq.head.toUInt64 | .newCap => (grow x.val).deq.cap.toUInt64
  object b := if b then (grow x.val).deq.image.storage else x.val.deq.image.storage
  policy := x.val.policy
  memory i := if i = 0 then x.val.mem else (grow x.val).mem

private def before : Frame := #[.object false,reg .head,reg .cap]
private def after : Frame := #[.object true,reg .newHead,reg .newCap]
private def allocIn := before ++ #[reg .next,.word (.lit 0)]
private def allocOut := after ++ #[reg .next,.word (.lit 0)]

private theorem fits (x : Input α s) : Next.possible x.val.deq.cap = s.1 := congrArg Prod.fst x.property
private theorem issued (x : Input α s) : (grow x.val).ok = s.2 := congrArg Prod.snd x.property

private def doubling (p : Checked) (s) : Summarize (env (α:=α) (s:=s)) p :=
  Pattern.worker ⟨#[reg .cap],s.1,#[reg .next],0⟩
    (fun x => Next.Input.mk x.val.deq.cap x.val.valid.fits x.val.policy x.val.mem)
    (fun x => by unfold Next.spec; rw [fits x]; rfl) (Next.certify? p)

private def allocation (p : Checked) (s : Bool × Bool) (h : s.1 = true) : Summarize (env (α:=α) (s:=s)) p :=
  let small (x : Input α s) : x.val.deq.cap < top := of_decide_eq_true ((fits x).trans h)
  let request (x : Input α s) : Reallocate.Input α := ⟨x.val,increase x.val,false,growth x.val (small x)⟩
  Pattern.worker ⟨allocIn,s.2,allocOut,1⟩ request
    (fun x => by
      have same : (request x).outcome = grow x.val := (if_pos (small x)).symm
      unfold Reallocate.Input.spec
      rw [same,issued x]; rfl) (Reallocate.certify? p)

private def reader (p : Checked) (s : Bool × Bool) : Reader (env (α:=α) (s:=s)) p where
  worker proc f m := doubling p s proc f m <|> if h : s.1 then allocation p s h proc f m else none

private def pattern (s : Bool × Bool) : Pattern Mark Bool :=
  ⟨before,s.1 && s.2,if s.1 then after else before,if s.1 then 1 else 0⟩

private def cases_ (p : Checked) : Cases (spec (α:=α)) (Bool × Bool) Mark Bool p where
  all := [(false,false),(false,true),(true,false),(true,true)]
  covers := by rintro ⟨_ | _,_ | _⟩ <;> decide
  classify := label
  world _ := env
  pattern := pattern
  meaning s x := by
    unfold spec pattern
    cases h : s.1
    · have same : grow x.val = stay x.val false := if_neg (of_decide_eq_false ((fits x).trans h))
      rw [same]; rfl
    · rw [←issued x]; rfl
  reader := reader p

def certify? (p : Checked) (proc : CheckedProc) : Option (Certificate p proc α) := (cases_ p).certify? proc
end Grow

end Reserve

end Vive.Core.Reference.Library.WordDeque
