-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Remove.Slots

/-! Connect the preflight, extraction and selected shift_hole call to
    the original target and the sequence with that position erased. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Remove
open Adapter

private def step (s : Case) := if s.back then lit 1 else reg .reverse
private def left (s : Case) := if s.back then reg .rem else reg .input
private def enter (s : Case) : Frame := #[obj .hole,reg .bucket,step s,left s,reg .cap]
private def leave (s : Case) : Frame := #[obj .shifted,reg .last,step s,lit 0,reg .cap]

private theorem start (x : Input α s) : (env x).slots (enter s) = before x.val := by
  unfold before stride units enter step left
  rw [next x]
  cases s.back
  · simp [index]; rfl
  · rfl
private theorem done (x : Input α s) : (env x).slots (leave s) = after x.val := by
  unfold after stride leave step; rw [next x]; cases s.back <;> rfl

private def shift {s : Case} (c : Hole.Certificate p proc α) (ok : s.found) : Summary (env (α:=α) (s := s)) p (entry env proc (enter s)) m :=
  ⟨true,leave s,m,c.cost,false,fun x => by
    have run := c.shifts (trip (more x ok))
    rw [entering,leaving,travel] at run
    dsimp only; rw [entry,start,done]; exact run,by intro h; contradiction⟩

private theorem bounded (x : Input α s) (ok : s.found) : index x.val < x.val.deq.cap :=
  Nat.lt_of_lt_of_le (more x ok) x.val.valid.bound

private theorem wrap (x : Input α s) (ok : s.found) :
    DequeRead.wrapped (x.val.deq.head+index x.val).toUInt64 x.val.deq.cap.toUInt64 = (bucket x.val).toUInt64 :=
  x.val.valid.wrap _ (Nat.le_of_lt (bounded x ok))

private def worker [DecidableEq Instr] (p : Checked) (s : Case) : Summarize (env (α:=α) (s := s)) p := fun proc f m => do
  if ok : s.found then
    if h : f = enter s then
      let c ← Hole.certify? p proc
      return h ▸ shift c ok
    Wrap.worker (env := env (s := s)) (.ref .sum) (.ref .cap) (.ref .bucket) (fun x => wrap x ok) proc f m
  else none

private def got (α : Type) [Resident α] (f : Frame) (i j) := (f.set! i (obj .hole)).set! j (item α)
private theorem take (x : Input α s) (ok : s.found) (f : Frame)
    (held : Image.located f i .original) (arg : f.number? a = some (.ref .bucket)) :
    runOp policy ((env x).slots f) m (.stake i a j) = .ok ⟨true,(env x).slots (got α f i j),m⟩ := by
  have v := x.val.valid
  have at_ := bounded x ok
  have addr : Image.Address ((env x).slots f) a (x.val.deq.pos (index x.val)) :=
    ⟨_,(env x).arg arg,v.physical_word at_⟩
  have src : Image.Holds ((env x).slots f) i x.val.deq.image := metrics.holds x held
  have idx := more x ok
  rw [src.take addr (v.position at_) (v.live idx),v.erased idx,got,Env.put,Env.put,item_value]; rfl
private def extract (s : Case) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (env (α:=α) (s := s)) op f m) :=
  match op with
  | .stake i a j =>
    if h : s.found ∧ Image.located f i .original ∧ f.number? a = some (.ref .bucket) then
      some ⟨true,got α f i j,m,fun x => take x h.1 f h.2.1 h.2.2⟩ else none
  | _ => none

private theorem guard_ (x : Input α s) : IR.Cmp.lt.eval x.val.a x.val.deq.len.toUInt64 = s.found := by
  simpa using (cmp_lt x.val.a.toNat_lt x.val.valid.length).trans (found x)
private theorem smaller (x : Input α s) : IR.Cmp.lt.eval (remaining x.val).toUInt64 x.val.a = s.back := by
  have fit : remaining x.val < 2^64 := by have := x.val.valid.length; unfold remaining; omega
  simpa using (cmp_lt fit x.val.a.toNat_lt).trans (back x)
private theorem finalSlot (x : Input α s) (ok : s.found) :
    IR.Cmp.eq.eval (x.val.deq.head+1).toUInt64 x.val.deq.cap.toUInt64 = s.wrap :=
  (equals (x.val.valid.add (capacity (more x ok))) x.val.valid.word).trans (wraps x)
private theorem count_ (x : Input α s) (ok : s.found) : x.val.deq.len.toUInt64-x.val.a = (dist x.val).toUInt64 := by
  simpa [index,dist] using word_sub (Nat.le_of_lt (more x ok))
private theorem distance (x : Input α s) (ok : s.found) : (dist x.val).toUInt64-1 = (remaining x.val).toUInt64 := by
  have bound : index x.val < x.val.deq.len := more x ok
  exact word_sub (show 1 ≤ dist x.val by unfold dist; omega)

private def reader [DecidableEq Instr] (p : Checked) (s : Case) : Reader (env (α:=α) (s := s)) p where
  worker := worker p s
  primitive op f m := extract s op f m <|> metrics.effect? op f m <|> structured? values op f m
  compare op a b := match op,a,b with
    | .lt,.ref .input,.ref .len => some ⟨s.found,guard_⟩
    | .lt,.ref .rem,.ref .input => some ⟨s.back,smaller⟩
    | .eq,.ref .inc,.ref .cap => if h : s.found then some ⟨s.wrap,fun x => finalSlot x h⟩ else none
    | _,_,_ => none
  calculate op a b := match op,a,b with
    | .add,.ref .head,.ref .input => some ⟨.ref .sum,fun x => by
      change x.val.deq.head.toUInt64+x.val.a=(x.val.deq.head+x.val.a.toNat).toUInt64; simp⟩
    | .add,.ref .head,.lit n =>
      if h : n = 1 then some ⟨.ref .inc,fun _ => by subst n; exact (UInt64.ofNat_add ..).symm⟩ else none
    | .sub,.ref .len,.ref .input => if h : s.found then some ⟨.ref .distance,fun x => count_ x h⟩ else none
    | .sub,.ref .distance,.lit n =>
      if h : s.found ∧ n = 1 then
        some ⟨.ref .rem,fun x => by obtain ⟨ok,rfl⟩ := h; exact distance x ok⟩ else none
    | .sub,.ref .cap,.lit n =>
      if h : s.found ∧ n = 1 then
        some ⟨.ref .reverse,fun x => by obtain ⟨ok,rfl⟩ := h; exact word_sub (capacity (more x ok))⟩ else none
    | _,_,_ => none

private def both (f : Bool → List Case) := f false ++ f true
def cases_ [DecidableEq Instr] (p : Checked) : Cases (spec (α:=α)) Case Mark (Payload Mark State) p where
  all := both fun a => both fun b => both fun c => [⟨a,b,c⟩]
  covers := by rintro ⟨_ | _,_ | _,_ | _⟩ <;> decide
  classify := classify
  world _ := env
  pattern := pattern α
  meaning := meaning
  reader := reader p
def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) : Option (Certificate p proc) :=
  ScalarCall.certify? (cases_ p) proc false .one

end Remove

end Vive.Core.Reference.Library.WordDeque
