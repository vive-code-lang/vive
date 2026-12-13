-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Scalars
import Vive.Core.Reference.Refusal

namespace Vive.Core.Reference.Interleaving

/-- The caller tracks input origins and the worker tracks unique holders.
    They use the same transfers on scalar data and whole slots. -/
structure DataSlots (α : Type) where
  empty : α
  value : Entry.Data → α
  ref : Entry.Data → α
  data? : α → Option Entry.Data
  present : α → Bool

namespace DataSlots
variable {α : Type} [Inhabited α] (k : DataSlots α)

def scalar? (c : α) : Option Scalar :=
  match k.data? c with | some (.scalar t) => some t | _ => none
def word (a : Array α) (x : Arg) := Scalar.operand (fun i => k.scalar? a[i]!) x = some .word
instance (a x) : Decidable (k.word a x) := by unfold word; infer_instance
def clear (a : Array α) (ids : List Nat) := ids.foldl (fun row i => row.set! i k.empty) a
def unpack (a : Array α) (dst : List Nat) (ks : List Scalar) :=
  (dst.zip ks).foldl (fun row (i,t) => row.set! i (k.value (.scalar t))) a

structure Models (rel : α → Option Value → Prop) : Prop where
  vacant : rel k.empty none
  write : ∀ {d x}, d.accepts x → rel (k.value d) (some x)
  borrow : ∀ {d x}, d.accepts x → rel (k.ref d) (some (.reference x))
  read : ∀ {c v d}, rel c v → k.data? c = some d → ∃ x, v = some x ∧ d.accepts x
  occupied : ∀ {c v}, rel c v → v.isSome = k.present c

/-- Success transforms the given row. A possible refusal retains it. -/
inductive Rule (a : Array α) : Op → Array α × Bool → Prop where
  | set (h : k.word a x) : Rule a (.set d x) (a.set! d (k.value (.scalar .word)),false)
  | bin (h : k.word a x ∧ k.word a y) : Rule a (.bin f d x y) (a.set! d (k.value (.scalar .word)),false)
  | divmod (h : k.word a x ∧ k.word a y) :
      Rule a (.divmod q r x y) ((a.set! q (k.value (.scalar .word))).set! r (k.value (.scalar .word)),
        Operation.canTakeFailure (.divmod q r x y))
  | select (h : k.word a x ∧ k.word a y ∧ k.word a left ∧ k.word a right) :
      Rule a (.select f d x y left right) (a.set! d (k.value (.scalar .word)),false)
  | cmp (h : k.word a x ∧ k.word a y) : Rule a (.cmp f x y) (a,true)
  | scalar (h : Scalar.result? (fun i => k.scalar? a[i]!) f = some t) :
      Rule a (.scalar d f) (a.set! d (k.value (.scalar t)),ScalarInstr.canTakeFailure f)
  | copy (live : k.present a[i]!) : Rule a (.scalar d (.copy i)) (a.set! d a[i]!,false)
  | move (live : k.present a[i]!) : Rule a (.move i d) ((a.set! i k.empty).set! d a[i]!,false)
  | clear : Rule a (.clear i) (a.set! i k.empty,false)
  | expire : Rule a (.endLoans ids) (k.clear a ids,false)
  | borrow (h : k.data? a[i]! = some t) : Rule a (.borrow d i ⟨false,[]⟩) (a.set! d (k.ref t),false)
  | pack (h : xs.mapM (fun (i : Nat) => k.scalar? a[i]!) = some ts) :
      Rule a (.pack d xs) ((k.clear a xs).set! d (k.value (.product ts)),false)
  | unpack (h : k.data? a[i]! = some (.product ts)) :
      Rule a (.unpack i xs) (k.unpack (a.set! i k.empty) xs ts,false)
  | drop (h : k.data? a[i]! = some t) : Rule a (.drop i) (a.set! i k.empty,false)

def rule? (a : Array α) : (op : Op) → Option {e // k.Rule a op e}
  | .set _ x => if h : k.word a x then some ⟨_,.set h⟩ else none
  | .bin _ _ x y => if h : k.word a x ∧ k.word a y then some ⟨_,.bin h⟩ else none
  | .divmod _ _ x y => if h : k.word a x ∧ k.word a y then some ⟨_,.divmod h⟩ else none
  | .select _ _ x y l r =>
    if h : k.word a x ∧ k.word a y ∧ k.word a l ∧ k.word a r then some ⟨_,.select h⟩ else none
  | .cmp _ x y => if h : k.word a x ∧ k.word a y then some ⟨_,.cmp h⟩ else none
  | .scalar _ (.copy i) => if h : k.present a[i]! then some ⟨_,.copy h⟩ else none
  | .scalar _ f => match h : Scalar.result? (fun i => k.scalar? a[i]!) f with
    | some _ => some ⟨_,.scalar h⟩
    | none => none
  | .move i _ => if h : k.present a[i]! then some ⟨_,.move h⟩ else none
  | .clear _ => some ⟨_,.clear⟩
  | .endLoans _ => some ⟨_,.expire⟩
  | .borrow _ i ⟨false,[]⟩ => match h : k.data? a[i]! with
    | some _ => some ⟨_,.borrow h⟩
    | none => none
  | .pack _ xs => match h : xs.mapM (fun i => k.scalar? a[i]!) with
    | some _ => some ⟨_,.pack h⟩
    | none => none
  | .unpack i _ => match h : k.data? a[i]! with
    | some (.product _) => some ⟨_,.unpack h⟩
    | _ => none
  | .drop i => match h : k.data? a[i]! with
    | some _ => some ⟨_,.drop h⟩
    | _ => none
  | _ => none

variable {k : DataSlots α} {rel : α → Option Value → Prop} {a : Array α} {s : Slots}

theorem Models.scalars (m : k.Models rel) (h : SlotRelation rel a s) :
    Scalar.Readable (fun i => k.scalar? a[i]!) s := by
  intro i t found
  change k.scalar? a[i]! = some t at found
  unfold scalar? at found
  split at found <;> cases found
  obtain ⟨v,hv,typed⟩ := m.read (h.slot i) ‹_›
  exact ⟨v,liveAt_iff.mpr hv,typed⟩

private theorem Models.unpack (m : k.Models rel) (h : SlotRelation rel a s) (values : Entry.Values ks vs) (dst : List Nat) :
    SlotRelation rel (k.unpack a dst ks) ((dst.zip vs).foldl (fun slots (i,x) => slots.set! i (some x)) s) := by
  induction values generalizing dst s a with
  | nil => cases dst <;> exact h
  | cons head rest ih =>
    cases dst with
    | nil => exact h
    | cons i dst => exact ih (h.put i (m.write (d := .scalar _) head)) dst

private theorem release (good : Entry.Data.accepts t x) : Reference.release x mem = mem := by
  cases t with
  | scalar k => cases k <;> cases x <;> first | contradiction | simp [Reference.release]
  | product ts => cases x <;> first | contradiction | exact Entry.Values.release good

theorem Rule.sound (step : k.Rule a op e) (m : k.Models rel) (h : SlotRelation rel a s) :
    (∃ out, runOp policy s mem op = .ok ⟨true,out,mem⟩ ∧ SlotRelation rel e.1 out) ∨
    (e.2 = true ∧ runOp policy s mem op = .ok ⟨false,s,mem⟩) := by
  have nums := m.scalars h
  have put (i : Nat) (v : UInt64) := h.put i (m.write (d := .scalar .word) (x := .word v) True.intro)
  cases step with
  | set arg =>
    obtain ⟨w,hw⟩ := nums.word arg
    exact .inl ⟨_,by simp [runOp,hw,bind,Except.bind,pure,Except.pure] <;> rfl,put _ w⟩
  | @bin x y f d args =>
    obtain ⟨u,hu⟩ := nums.word args.1
    obtain ⟨v,hv⟩ := nums.word args.2
    exact .inl ⟨_,by simp [runOp,hu,hv,bind,Except.bind,pure,Except.pure] <;> rfl,put d (f.eval u v)⟩
  | @divmod x y q r args =>
    obtain ⟨u,hu⟩ := nums.word args.1
    obtain ⟨v,hv⟩ := nums.word args.2
    by_cases zero : v == 0
    · refine .inr ⟨?_,by simp [runOp,hu,hv,zero,bind,Except.bind,pure,Except.pure]⟩
      cases y with
      | lit _ => cases Except.ok.inj hv; exact zero
      | reg _ => rfl
    · exact .inl ⟨_,by simp [runOp,hu,hv,zero,bind,Except.bind,pure,Except.pure] <;> rfl,
        (put q (u / v)).put r (m.write (d := .scalar .word) (x := .word (u % v)) True.intro)⟩
  | @select x y l r f d args =>
    obtain ⟨u,hu⟩ := nums.word args.1
    obtain ⟨v,hv⟩ := nums.word args.2.1
    have selected : k.word a (if f.eval u v then l else r) := by split <;> first | exact args.2.2.1 | exact args.2.2.2
    obtain ⟨w,hw⟩ := nums.word selected
    exact .inl ⟨_,by simp [runOp,hu,hv,hw,bind,Except.bind,pure,Except.pure] <;> rfl,put d w⟩
  | @cmp x y f args =>
    obtain ⟨u,hu⟩ := nums.word args.1
    obtain ⟨v,hv⟩ := nums.word args.2
    cases yes : f.eval u v
    · exact .inr ⟨rfl,by simp [runOp,hu,hv,yes,bind,Except.bind,pure,Except.pure]⟩
    · exact .inl ⟨_,by simp [runOp,hu,hv,yes,bind,Except.bind,pure,Except.pure],h⟩
  | @scalar op t d kind =>
    rcases nums.execute (d := d) (m := mem) (policy := policy) kind with ⟨v,run,ok⟩ | refused
    · exact .inl ⟨_,run,h.put d (m.write (d := .scalar t) ok)⟩
    · exact .inr ⟨(runOp_outcome refused).resolve_left (by simp),refused⟩
  | @copy i d live | @move i d live =>
    obtain ⟨v,loc⟩ := Option.isSome_iff_exists.mp ((m.occupied (h.slot i)).trans live)
    have cell := loc ▸ h.slot i
    refine .inl ⟨_,by simp [runOp,scalarResult,liveAt_iff.mpr loc,bind,Except.bind,pure,Except.pure] <;> rfl,?_⟩
    first | exact h.put d cell | exact (h.put i m.vacant).put d cell
  | clear => exact .inl ⟨_,rfl,h.put _ m.vacant⟩
  | expire => exact .inl ⟨_,rfl,h.clear _ _ _ m.vacant⟩
  | borrow kind =>
    obtain ⟨v,loc,valid⟩ := m.read (h.slot _) kind
    exact .inl ⟨_,by simp [runOp,Entry.target (liveAt_iff.mpr loc),bind,Except.bind,pure,Except.pure] <;> rfl,
      h.put _ (m.borrow valid)⟩
  | pack shape =>
    obtain ⟨vs,loc,typed⟩ := Entry.Values.collect shape nums
    exact .inl ⟨_,by simp [runOp,loc,bind,Except.bind,pure,Except.pure] <;> rfl,
      (h.clear _ _ _ m.vacant).put _ (m.write (d := .product _) (x := .record vs) typed)⟩
  | @unpack i _ _ shape =>
    obtain ⟨v,loc,typed⟩ := m.read (h.slot _) shape
    cases v <;> try contradiction
    exact .inl ⟨_,by simp [runOp,liveAt_iff.mpr loc,bind,Except.bind,pure,Except.pure] <;> rfl,
      m.unpack (h.put i m.vacant) typed _⟩
  | drop kind =>
    obtain ⟨v,loc,valid⟩ := m.read (h.slot _) kind
    exact .inl ⟨_,by simp [runOp,liveAt_iff.mpr loc,release valid,bind,Except.bind,pure,Except.pure] <;> rfl,h.put _ m.vacant⟩

end DataSlots
end Vive.Core.Reference.Interleaving
