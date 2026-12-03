-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Find.Kernel

/-! The metadata and indexed reads use the actual buffer primitives.
    Search clients can call a worker whose loop was proved separately. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Read
open Adapter

private def branch (r : Request) : Query → Bool
  | .len | .capacity => true
  | .get => r.vec.items[r.a.toNat]?.isSome
  | .isEmpty => decide (r.vec.len = 0)
  | .find | .contains => r.vec.found r.a

private abbrev Input (q : Query) (s : Bool) := Adapter.Sample (fun r => branch r q) s
private inductive Mark where | key | len | cap | read | pos
  deriving DecidableEq

private abbrev Slot := Symbol Mark (Payload Mark Unit)
private abbrev Frame := Structured Mark Unit
private def view : Slot := .object (.ref (.atom ()))
private def reg (v : Mark) : Slot := .word (.ref v)
private def lit (n : UInt64) : Slot := .word (.lit n)

private def values (r : Request) : Env Mark Unit where
  scalar
    | .key => r.a
    | .len => r.vec.len.toUInt64
    | .cap => r.vec.cap.toUInt64
    | .read => r.vec.items[r.a.toNat]?.getD 0
    | .pos => (r.vec.position r.a).toUInt64
  object _ := r.vec.owner
  policy := r.policy
  memory _ := r.mem
  units := r.vec.position r.a
private abbrev environment (r : Request) := (values r).structured
private abbrev env (q : Query) (s : Bool) (x : Input q s) := environment x.val

private def fields (q : Query) (tag payload : Slot) : Frame :=
  if q.keyed then #[view,reg .key,tag,payload] else #[view,tag,payload]
private def args (q : Query) := fields q .vacant .vacant

private def out (q : Query) (s : Bool) := match q with
  | .len => fields q (lit 0) (reg .len)
  | .capacity => fields q (lit 0) (reg .cap)
  | .get => if s then fields q (lit 0) (reg .read) else fields q (lit 1) (lit 0)
  | .find => if s then fields q (lit 0) (reg .pos) else fields q (lit 1) (lit 0)
  | .isEmpty | .contains => fields q (lit 0) (lit (if s then 1 else 0))

private theorem output (q : Query) (r : Request) : (environment r).slots (out q (branch r q)) = q.output r := by
  cases q
  case len | capacity => rfl
  case isEmpty =>
    by_cases lt : r.vec.len = 0 <;> simp only [out,branch,Query.output,Query.answer,lt,decide_true,
      decide_false,↓reduceIte] <;> rfl
  case find | contains =>
    cases e : r.vec.found r.a <;> simp only [out,branch,Query.output,Query.answer,e] <;> rfl
  case get =>
    cases h : r.vec.items[r.a.toNat]? with
    | none => simp only [out,branch,Query.output,Query.answer,h]; rfl
    | some v =>
      simp only [out,branch,Query.output,Query.answer,h]
      change #[some r.vec.view,word r.a,word 0,word (r.vec.items[r.a.toNat]?.getD 0)] = _
      rw [h]; rfl

private theorem match_ (x : Input q s) (role : q = .find ∨ q = .contains) : branch x.val .find = s := by
  rcases role with rfl | rfl <;> exact x.property

private def find (role : q = .find ∨ q = .contains) (d : Find.Certificate p proc) :
    Summary (env q s) p (entry (env q s) proc (args .find)) m :=
  ⟨true,out .find s,m,d.cost,false,fun x => by
    have run := d.finds x.val
    rw [←output .find x.val,match_ x role] at run
    exact run,by intro h; contradiction⟩

private def worker (p : Checked) (q : Query) (s : Bool) : Summarize (env q s) p := fun proc f _ => do
  if role : q = .find ∨ q = .contains then
    if h : f = args .find then return h ▸ find role (← Find.certify? p proc)
  none

private theorem empty (x : Input .isEmpty s) :
    IR.Cmp.eq.eval x.val.vec.len.toUInt64 0 = s := by
  have e : decide (x.val.vec.len = 0) = s := x.property
  apply Bool.eq_iff_iff.mpr
  have := x.val.valid.length
  simp [IR.Cmp.eval,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' this,←e]

private def item : Slot := .object (.ref (.word (.ref .read)))

private theorem read {f : Frame} (x : Input .get s) (src : f[i]? = some view) (arg : f.number? j = some (.ref .key)) :
    runOp x.val.policy ((environment x.val).slots f) m (.borrowCell dst i j) =
      .ok ⟨s,(environment x.val).slots (if s then f.set! dst item else f),m⟩ := by
  have live : Buffer.Holds ((environment x.val).slots f) i x.val.vec := .inr ((environment x.val).live src rfl)
  have idx : readArg ((environment x.val).slots f) j = .ok x.val.a := (environment x.val).arg arg
  have e : x.val.vec.items[x.val.a.toNat]?.isSome = s := x.property
  have rep : (environment x.val).value item = some (.reference (.word (x.val.vec.items[x.val.a.toNat]?.getD 0))) := rfl
  rw [live.borrow idx]
  cases s <;> cases h : x.val.vec.items[x.val.a.toNat]? <;> simp [h] at e
  · rfl
  · simp only [↓reduceIte,Env.put,rep,h]; rfl

private def primitive (q : Query) (s : Bool) (op : Op) (f : Frame) (m : Nat) :
    Option (Adapter.Effect (env q s) op f m) := match op with
  | .len dst i => if h : f[i]? = some view then
      some ⟨true,f.set! dst (reg .len),m,fun x => by
        have src : Buffer.Holds ((env q s x).slots f) i x.val.vec := .inr ((env q s x).live h rfl)
        dsimp only; rw [src.len_op,Env.put]; rfl⟩ else none
  | .capacity dst i => if h : f[i]? = some view then
      some ⟨true,f.set! dst (reg .cap),m,fun x => by
        have src : Buffer.Holds ((env q s x).slots f) i x.val.vec := .inr ((env q s x).live h rfl)
        dsimp only; rw [src.cap_op,Env.put]; rfl⟩ else none
  | .borrowCell dst i j =>
    if h : q = .get ∧ f[i]? = some view ∧ f.number? j = some (.ref .key) then
      some ⟨s,if s then f.set! dst item else f,m,fun x => by
        obtain ⟨rfl,h,pos⟩ := h
        exact read x h pos⟩
    else none
  | op => structured? (fun x : Input q s => values x.val) op f m

private def reader (p : Checked) (q : Query) (s : Bool) : Reader (env q s) p where
  worker := worker p q s
  primitive := primitive q s
  compare f a b := match f,a,b with
    | .eq,.ref .len,.lit n => if h : q = .isEmpty ∧ n = 0 then some ⟨s,fun x => by
        obtain ⟨rfl,rfl⟩ := h; exact empty x⟩ else none
    | _,_,_ => none

private def cases_ (p : Checked) (q : Query) : Cases q.call Bool Mark (Payload Mark Unit) p where
  all := [false,true]
  covers := by intro s; cases s <;> decide
  classify r := branch r q
  world := env q
  pattern s := ⟨args q,true,out q s,0⟩
  meaning s x := by
    have eq := output q x.val
    rw [show branch x.val q = s from x.property] at eq
    unfold Pattern.eval Query.call
    rw [←eq]; cases q <;> rfl
  reader := reader p q

def certify? (p : Checked) (proc : CheckedProc) (q : Query) : Option (Certificate p proc q) := do
  if shape : Shape proc true (if q.keyed then 1 else 0) then
    return ⟨shape,← (cases_ p q).certify? proc⟩
  none

end Read

end Vive.Core.Reference.Library.WordVector
