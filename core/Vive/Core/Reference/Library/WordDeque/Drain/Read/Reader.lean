-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Read.Slots

/-! Discharge the selected length and endpoint paths. A live
    step takes the selected physical slot exactly once before
    advancing its corresponding unread boundary. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain
open Adapter

namespace Read
private theorem end_ (x : Input α b) :
    IR.Cmp.eq.eval x.val.d.unread.first.toUInt64 x.val.d.unread.stop.toUInt64 = !b := by
  rw [equals x.val.valid.front_fit x.val.valid.back_fit]
  simp only [x.val.valid.empty,decide_not]
  exact congrArg Bool.not x.property

private theorem pred_ (x : Input α true) : x.val.d.unread.stop.toUInt64 - 1 = (x.val.d.unread.stop-1).toUInt64 := by
  have ok : x.val.d.unread.first < x.val.d.unread.stop := live x
  exact word_sub (show 1 ≤ x.val.d.unread.stop by omega)
private theorem plus (s : Side) (x : Input α b) :
    (env s b x).scalar .head+(env s b x).scalar (index s) = (env s b x).scalar .sum := by
  cases s <;> exact (UInt64.ofNat_add ..).symm
private theorem bound (x : Input α true) (s) : x.val.d.pos s < x.val.d.v.cap :=
  Nat.lt_of_lt_of_le (x.val.valid.position (live x) s) x.val.valid.ring.bound
private theorem wrapped (s : Side) (x : Input α true) :
    DequeRead.wrapped (env s true x |>.scalar .sum) (env s true x |>.scalar .cap) = (env s true x).scalar .pos :=
  x.val.valid.ring.wrap _ (Nat.le_of_lt (bound x s))
private def output (α : Type) [Resident α] (f : Frame) (i j) := (f.set! i (obj .next)).set! j (item α)
private theorem take (s : Side) (x : Input α true) (f : Frame) (h : f.object? i = some (.atom .old))
    (a : f.number? key = some (.ref .pos)) :
    runOp policy ((env s true x).slots f) m (.stake i key j) = .ok ⟨true,(env s true x).slots (output α f i j),m⟩ := by
  let d := x.val.d
  have r := x.val.valid
  have slot : Image.Holds ((env s true x).slots f) i d.image := .inl ((env s true x).held h)
  have p : Image.Address ((env s true x).slots f) key (d.v.pos (d.pos s)) :=
    ⟨_,(env s true x).arg a,r.ring.physical_word (bound x s)⟩
  rw [slot.take p (r.ring.position (bound x s)) (r.live (live x) s),r.consumed (live x) s,output,Env.put,Env.put,rendered]; rfl

private def transfer (s : Side) (b : Bool) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env (α:=α) s b) op f m) :=
  match b,op with
  | true,.stake i a j =>
    if h : f.object? i = some (.atom .old) ∧ f.number? a = some (.ref .pos) then
      some ⟨true,output α f i j,m,fun x => take s x f h.1 h.2⟩ else none
  | _,_ => none

private def worker [DecidableEq Instr] (p : Checked) (s : Side) : (b : Bool) → Summarize (env (α:=α) s b) p
  | true => Wrap.worker (.ref .sum) (.ref .cap) (.ref .pos) (wrapped s)
  | false => fun _ _ _ => none
private def calculate (s : Side) (b : Bool) (op : IR.Bin) (a c : Number Mark) :
    Option (Calculation (env (α:=α) s b) op a c) := match b,op,a,c with
  | _,.sub,.ref .back,.ref .front => some ⟨.ref .size,fun x => word_sub x.val.valid.order⟩
  | true,.sub,.ref .back,.lit n => if h : n=1 then some ⟨.ref .dec,fun x => by subst n; exact pred_ x⟩ else none
  | _,.add,.ref .front,.lit n => if h : n=1 then some ⟨.ref .inc,fun _ => by subst n; exact (UInt64.ofNat_add ..).symm⟩ else none
  | _,.add,.ref .head,.ref k => if h : k = index s then some ⟨.ref .sum,fun x => by subst k; exact plus s x⟩ else none
  | _,_,_,_ => none
private def reader [DecidableEq Instr] (p : Checked) (s : Side) (b : Bool) : Reader (env (α:=α) s b) p where
  primitive op f m := transfer s b op f m <|> (metrics s b).effect? op f m <|> structured? (values s) op f m
  compare op a c := match op,a,c with
    | .eq,.ref .front,.ref .back => some ⟨!b,end_⟩
    | .eq,.ref .size,.lit n => if h : n = 0 then some ⟨!b,fun x => by
      subst n
      change IR.Cmp.eq.eval x.val.d.left.toUInt64 0 = !b
      have fits : x.val.d.left < 2^64 := Nat.lt_of_le_of_lt (Nat.sub_le ..) x.val.valid.back_fit
      rw [isZero fits]
      simp only [Cursor.left,Window.left,Nat.sub_eq_zero_iff_le,←Nat.not_lt,decide_not]
      exact congrArg Bool.not x.property⟩ else none
    | _,_,_ => none
  calculate := calculate s b
  worker := worker p s b

private def paths [DecidableEq Instr] (p : Checked) (s : Side) (spec_ : Context α → Call)
    (pattern_ : Bool → Pattern Mark Part)
    (h : ∀ b x, (pattern_ b).eval (env s b x) = spec_ x.val) : Cases spec_ Bool Mark Part p where
  all := [false,true]
  covers := by intro b; cases b <;> decide
  classify := classify
  world := env s
  pattern := pattern_
  meaning := h
  reader := reader p s

def lenPaths [DecidableEq Instr] (p : Checked) := paths p .front (length (α:=α)) (fun _ => lenPattern) (fun _ _ => rfl)

def length? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Implementation (length (α:=α)) p proc) :=
  (lenPaths p).certify? proc
def next? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (s : Side) (f : Option Collection.Dense.Edit.Format) :
    Option (Implementation (advance (α:=α) s f) p proc) :=
  let c := paths p s (advanceRaw s) (pattern α s) (meaning s)
  match f with
  | none => c.certify? proc
  | some form => form.read? c (fun _ _ => ⟨_,rfl⟩) proc

end Read

end Drain

end Vive.Core.Reference.Library.WordDeque
