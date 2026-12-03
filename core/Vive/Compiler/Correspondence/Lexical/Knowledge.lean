-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Layout
import Vive.Compiler.Correspondence.Homes
import Vive.Core.Reference.Provider.Execution
import Vive.Core.Difference.Reference

/-! The selected graph can forward an operand through a copy. Recover
    every home known by the existing copy analysis at the current visit.
    The reaching history is propagated with the Reference execution. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.IR Core.Reference

private def supplied : Provider.Supply := fun _ _ _ _ => True

def Reached (p : Checked) (policy : RunPolicy) (q : CheckedProc) (x : Machine.Next) :=
  ∃ initial : Slots, initial.size = q.decl.slots.length ∧ Provider.validNext p policy supplied q initial x

theorem Reached.initial (size : (entrySlots q args).size = q.decl.slots.length) :
    Reached p policy q (.next (Machine.frame q args) [] m) :=
  ⟨_,size,_,.root,.entry⟩

theorem Reached.walk (seen : Reached p policy q x.1)
    (span : Region.Walk (Region.Reference.step p policy oracle) n x ev y) :
    Reached p policy q y.1 := by
  induction span with
  | nil => exact seen
  | @cons x _ y _ _ _ ran _ ih =>
    rcases x with ⟨x,a⟩; rcases y with ⟨y,b⟩
    cases x with
    | stop _ _ => cases ran
    | next _ _ _ =>
      obtain ⟨s,h,prior⟩ := seen
      exact ih ⟨s,h,ran.2.valid (by unfold Provider.Supplies supplied; intros; trivial) prior⟩

theorem Reached.visit (seen : Reached p policy q (.next ⟨q,pc,slots⟩ [] m)) :
    ∃ s : Slots, s.size = q.decl.slots.length ∧ Analysis.Visit (RawStep q policy) s pc slots := by
  obtain ⟨s,h,_,parents,path⟩ := seen
  cases parents
  exact ⟨s,h,path.toRaw⟩

private def content (slots : Slots) : Arg → Result Value
  | .lit w => .ok (.word w)
  | .reg i => liveAt slots i

private theorem home_iff : content slots a = .ok (.word w) ↔ atHome slots w a := by
  cases a with
  | lit _ => simp [content,atHome]
  | reg i =>
    cases h : slots[i]? with
    | none => simp [atHome,content,liveAt,h,throw]
    | some val => cases val <;> simp [atHome,content,liveAt,h,throw]

/-- Computing an alias produces the next state eagerly. Returning a
    bare lookup function here would repeat both operand reads whenever
    a later instruction reads any slot in the resulting bank. -/
private def learn (s : State) (i : Nat) (a : Arg) : State :=
  match s.bank.get i, s.bank.arg a with
  | none, some t => s.put i t
  | some t, none =>
    match a with
    | .reg j => s.put j t
    | .lit _ => s
  | some t, some u => if t = u then s else (s.assume ⟨.equal,t,u⟩).put i u
  | _, _ => s

private theorem hold_put {b : Bank} (h : b.holds v slots) (home : atHome slots (Term.eval v t) (.reg i)) :
    (b.put i (.word t)).holds v slots := by
  intro k
  by_cases eq : k = i
  · subst k
    simpa [Bank.put,Cell.holds,atHome] using home
  · simpa [Bank.put,eq] using h k

private theorem learn_valid {s : State} (h : s.Valid v slots width)
    (same : content slots (.reg i) = content slots a) : (learn s i a).Valid v slots width := by
  unfold learn
  split
  · rename_i t _ hit
    have known := home_iff.mp (same.trans (home_iff.mpr (Bank.home h.bank hit)))
    exact ⟨h.facts,hold_put h.bank known,h.size⟩
  · rename_i t hit _
    cases a with
    | reg j =>
      have known := home_iff.mp (same.symm.trans (home_iff.mpr (Bank.value h.bank hit)))
      exact ⟨h.facts,hold_put h.bank known,h.size⟩
    | lit _ => exact h
  · rename_i t u l r
    split
    · exact h
    · have known := home_iff.mp (same.trans (home_iff.mpr (Bank.home h.bank r)))
      rw [home_iff.mpr (show atHome slots _ (.reg i) from Bank.value h.bank l),home_iff.mpr (Bank.home h.bank r)] at same
      have eq : Test.holds v ⟨.equal,t,u⟩ := congrArg UInt64.toNat (Value.word.inj (Except.ok.inj same))
      exact ⟨(h.assume eq).facts,hold_put h.bank known,h.size⟩
  · exact h

private def copies (s : State) : Frame.Homes.Facts → State
  | [] => s
  | (i,arg)::xs => copies (learn s i arg) xs

private theorem copies_valid {s : State} (h : s.Valid v slots width) (copy : Frame.Homes.Holds xs slots) :
    (copies s xs).Valid v slots width := by
  induction xs generalizing s with
  | nil => exact h
  | cons pair _ ih =>
    rcases pair with ⟨i,a⟩
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp copy
    exact ih (learn_valid h (by cases a <;> exact head)) tail

private def subtraction (q : CheckedProc) (pc : Nat) : Option (Nat × Arg) :=
  match q.code[pc]? with
  | some (.step (.bin .sub _ (.reg high) low) ..) => some (high,low)
  | _ => none

private def demand (pc high : Nat) : Arg → GapPlan.Demand
  | .reg low => ⟨pc,.word high,.word low,0⟩
  | .lit w => ⟨pc,.word high,.zero,w.toNat⟩

structure Knowledge (q : CheckedProc) where
  copies : Option (Array (Option Frame.Homes.Facts))
  known : copies = Frame.Homes.infer q
  order : GapPlan.Plan q

def Knowledge.infer (q : CheckedProc) : Knowledge q :=
  let inputs := (Array.range q.code.size).filterMap fun pc => do
    let (hi,lo) ← subtraction q pc
    return demand pc hi lo
  ⟨Frame.Homes.infer q,rfl,GapPlan.analyze q inputs⟩

private def ordered (order : GapPlan.Plan q) (pc : Nat) (s : State) : State :=
  match subtraction q pc with
  | some (hi,lo) =>
    if order.proves (demand pc hi lo) then
      match s.bank.arg (.reg hi), s.bank.arg lo with
      | some x, some y => s.assume ⟨.atMost,y,x⟩
      | _, _ => s
    else s
  | none => s

private theorem underflow (order : GapPlan.Plan q) (path : Analysis.Visit (RawStep q policy) start pc slots)
    (ok : order.proves (demand pc hi lo) = true)
    (left : readArg slots (.reg hi) = .ok high) (right : readArg slots lo = .ok low) :
    low.toNat ≤ high.toNat := by
  cases lo with
  | reg _ =>
    have val := order.gap_on_visit path ok
    simpa [GapPlan.values,demand,Range.seen left,Range.seen right] using val
  | lit k =>
    cases right
    have val := order.gap_on_visit path ok
    simpa [GapPlan.values,demand,Range.seen left] using val

private theorem ordered_valid (order : GapPlan.Plan q) (path : Analysis.Visit (RawStep q policy) start pc slots)
    (hv : State.Valid s v slots w) : (ordered order pc s).Valid v slots w := by
  unfold ordered
  split <;> try exact hv
  split <;> try exact hv
  rename_i ok
  split <;> try exact hv
  rename_i l r
  exact hv.assume (underflow order path ok (Bank.read hv.bank l) (Bank.read hv.bank r))

def State.known (hints : Knowledge q) (pc : Nat) (s : State) :=
  let aliases := (hints.copies.bind (fun table => table[pc]?.join)).getD []
  ordered hints.order pc (copies (copies s aliases) aliases.reverse)

theorem Reached.known (seen : Reached p policy q (.next ⟨q,pc,slots⟩ [] m)) (hints : Knowledge q)
    (hv : State.Valid s v slots q.decl.slots.length) :
    (s.known hints pc).Valid v slots q.decl.slots.length := by
  obtain ⟨_,size,path⟩ := seen.visit
  have copy := Frame.Homes.knowledge size path
  unfold Frame.Homes.known at copy
  rw [←hints.known] at copy
  apply ordered_valid _ path
  exact copies_valid (copies_valid hv copy) (fun eq h => copy eq (List.mem_reverse.mp h))

end Vive.Compiler.Correspondence.Lexical
