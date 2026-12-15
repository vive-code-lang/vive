-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Replacements
import Vive.Compiler.Optimization.LoadResult
import Vive.Core.Reference.Refusal
import Vive.Core.Reference.Machine
import Vive.Core.Reference.FrameOccupancy.Ready.Operands
import Vive.Compiler.Correspondence.Homes
import Vive.Compiler.Optimization.FieldWords
import Vive.Compiler.Optimization.WordGuards
import Vive.Compiler.Optimization.Cells
import Vive.Compiler.Optimization.Intervals.Row

/-! One-step validation for ordinary primitive instructions and jumps.
The criterion is equality of the next PC, memory and visible slots. A
hidden source slot has no release effect on a later fault. -/

namespace Vive.Compiler.Optimization
open Core Reference Visibility

open Correspondence.Frame

structure Point where
  records : List Record
  shape : Thunk FrameOccupancy.Composition.Facts
  copies : Thunk Homes.Facts
  loans : Thunk Loans.Facts
  cells : Thunk Cells.Facts
  intervals : Thunk Intervals.Row
  fieldWords : Thunk FieldWords.Facts
  worker : CheckedProc
  pc : Nat

structure Holds (facts : Point) (s : Slots) : Prop where
  typed : ∃ args, FrameOccupancy.Composition.Matches facts.records args facts.shape.get s
  words : Homes.Holds facts.copies.get s
  places : Loans.Holds facts.loans.get s
  cells : Cells.Holds facts.cells.get s
  intervals : Intervals.Holds facts.intervals.get s
  fieldWords : FieldWords.Holds facts.fieldWords.get s
  guard : WordGuards.Holds facts.worker facts.pc s

structure After where
  pc : Nat
  slots : Slots
  mem : Memory

def ordinary : Instr → Bool
  | .step (.call ..) .. => false
  | .step .. | .jump _ => true
  | _ => false

def perform (op : Instr) (policy : RunPolicy) (s : Slots) (mem : Memory) : Result After :=
  match op with
  | .step i yes no => (runOp policy s mem i).map fun e => ⟨if e.ok then yes else no,e.slots,e.mem⟩
  | .jump dst => .ok ⟨dst,s,mem⟩
  | _ => .error "expected an ordinary step or jump"

theorem performed (site : f.proc.code[f.pc]? = some i) (action : ordinary i) :
    Machine.advance p policy f stack mem = (perform i policy f.slots mem).map fun e =>
      .next {f with pc := e.pc,slots := e.slots} stack e.mem := by
  cases i with
  | ret _ | fault => contradiction
  | jump _ => simp [Machine.advance,site,perform,pure,Except.pure,Except.map]
  | step op y n =>
    let advance := fun (raw : Result Effect) => do
      let e ← raw
      return Machine.Next.next {f with pc := if e.ok then y else n,slots := e.slots} stack e.mem
    have same : Machine.advance p policy f stack mem = advance (runOp policy f.slots mem op) := by
      simp only [Machine.advance,site]
      cases op <;> first | rfl | contradiction
    rw [same]
    dsimp only [perform]
    cases runOp policy f.slots mem op <;> rfl

theorem perform_successor (ran : perform j policy t mem = .ok out) : out.pc ∈ j.successors := by
  cases j with
  | ret _ | fault => cases ran
  | jump _ => cases ran; simp [Instr.successors,Instr.edges]
  | step op y n =>
    dsimp only [perform] at ran
    cases raw : runOp policy t mem op <;> rw [raw] at ran
    · contradiction
    · cases ran; exact runOp_successor raw

/-- Each reached continuation may have a different set of live temporaries. -/
abbrev Positions := Nat → Hidden

def Covers (positions : Positions) (changed : Hidden) (i : Instr) :=
  ∀ pc ∈ i.successors, changed.covered (positions pc)

instance (positions changed i) : Decidable (Covers positions changed i) := by unfold Covers; infer_instance

/-- Describe how two frames agree at a reached label. -/
abbrev Relation := Nat → Slots → Slots → Prop

abbrev visible (positions : Positions) : Relation := fun pc => Agree (positions pc)

inductive Paired (relation : Relation) : Result After → Result After → Prop where
  | error : Paired relation (.error msg) (.error other)
  | done (slots : relation pc a b) : Paired relation (.ok ⟨pc,a,m⟩) (.ok ⟨pc,b,m⟩)

abbrev Together (positions : Positions) := Paired (visible positions)

theorem Paired.result (both : Paired relation (.ok post) rhs) :
    ∃ target, rhs = .ok ⟨post.pc,target,post.mem⟩ ∧ relation post.pc post.slots target := by
  cases both
  exact ⟨_,rfl,by assumption⟩

structure Action (here : Slots → Slots → Prop) (next : Relation) (shape : Point) (before after : Instr) : Prop where
  left : ordinary before
  right : ordinary after
  step : ∀ {s t mem policy}, Holds shape s → here s t →
    Paired next (perform before policy s mem) (perform after policy t mem)

abbrev Local (m : Hidden) (next : Positions) := Action (Agree m) (visible next)

theorem Local.jump (arrives : m.covered (next dst)) : Local m next shape (.jump dst) (.jump dst) :=
  ⟨rfl,rfl,fun _ eq => .done (eq.widen arrives)⟩

theorem Local.same (ord : ordinary (.step op y n)) (safe : exposed (updated m op).visible op)
    (arrives : Covers next (updated m op) (.step op y n)) : Local m next shape (.step op y n) (.step op y n) := by
  refine ⟨ord,ord,?_⟩
  intro s t mem policy _ eq
  have effects := eq.operation (policy := policy) (mem := mem) safe
  cases lhs : runOp policy s mem op <;> cases rhs : runOp policy t mem op <;>
    simp only [lhs,rhs,Except.map] at effects <;> try contradiction
  · simp only [perform,lhs,rhs,Except.map]
    exact .error
  · rename_i left right
    have cover := arrives _ (runOp_successor lhs)
    have identical := Except.ok.inj effects
    have slots : Agree (updated m op) left.slots right.slots := congrArg Effect.slots identical
    have outcome := congrArg Effect.ok identical
    have memory := congrArg Effect.mem identical
    change left.ok = right.ok at outcome
    change left.mem = right.mem at memory
    simp only [perform,lhs,rhs,Except.map,←outcome,←memory]
    exact .done (slots.widen cover)

open FrameOccupancy.Composition in
private def light : Layout → Bool
  | .word | .octet | .fp _ | .reference _ => true
  | _ => false

open FrameOccupancy.Composition in
private theorem forgetLight (h : Shaped records k v) (safe : light k) : Hidden.forget v = none := by
  have clean : release v = id := by
    cases h <;> try contradiction
    all_goals funext m; simp [release]
  simp [Hidden.forget,clean]

open FrameOccupancy.Composition in
def inactive : Fact → Bool
  | .vacant => true
  | .possible k | .data k | .input _ k | .loan _ k => light k
  | _ => false

open FrameOccupancy.Composition in
theorem inert_of_inactive (h : Fact.Holds records args value f) (safe : inactive f) : Hidden.Inert value := by
  cases f <;> try contradiction
  case vacant => rw [h]; rfl
  case possible =>
    cases value
    · rfl
    · exact forgetLight (h _ rfl) safe
  case data => obtain ⟨_,rfl,shape⟩ := h; exact forgetLight shape safe
  case input => obtain ⟨_,_,rfl,shape⟩ := h; exact forgetLight shape safe
  case loan => obtain ⟨_,rfl,shape,_⟩ := h; exact forgetLight shape safe

def Removed (m out : Hidden) (shape : Point) (d : Nat) :=
  m.covered out ∧ d ∈ out ∧ inactive shape.shape.get[d]!

instance (m out shape d) : Decidable (Removed m out shape d) := by unfold Removed; infer_instance

/-- The erased write, its previous value, and the value that remains
in the other frame are all inert during a fault unwind. -/
theorem Local.skip (h : Removed m (next y) facts d) (ord : ordinary (.step op y n))
    (write : ∀ {s mem policy}, Holds facts s → ∃ v, release v = id ∧ runOp policy s mem op = .ok ⟨true,s.set! d (some v),mem⟩) :
    Local m next facts (.step op y n) (.jump y) := by
  refine ⟨ord,rfl,?_⟩
  intro s t mem policy known eq
  obtain ⟨v,clean,run⟩ := write (policy := policy) (mem := mem) known
  obtain ⟨_,typed⟩ := known.typed
  simp only [perform,run,Except.map,↓reduceIte]
  exact .done (eq.omit h.1 h.2.1 clean (inert_of_inactive (typed.slot d) h.2.2))

theorem Local.assign (removed : Removed m (next y) shape d) (ready : FrameOccupancy.Composition.WordOperand shape.shape.get x) :
    Local m next shape (.step (.set d x) y n) (.jump y) := by
  apply Local.skip removed rfl
  rintro s mem policy ⟨⟨_,valid⟩,_,_,_⟩
  obtain ⟨v,read⟩ := valid.word ready
  exact ⟨.word v,by funext m; simp [release],by simp only [runOp,read,bind,Except.bind,pure,Except.pure]⟩

/-- A successful checked load replaces its destination, and a refusal
leaves it intact. The two continuations can have different live slots. -/
private def permitsLoad (m : Hidden) (positions : Positions) (src : Nat) (index : Arg) (d y n : Nat) :=
  m.visible src && Visibility.argument m.visible index && (m.reveal d).covered (positions y) && m.covered (positions n)

open InlineAccess (load sample) in
private theorem Local.load (ready : permitsLoad m positions src index d y n) :
    Local m positions facts (.step (load fmt src index d) y n) (.step (load fmt src index d) y n) := by
  have regular : ordinary (.step (InlineAccess.load fmt src index d) y n) := by cases fmt <;> rfl
  refine ⟨regular,regular,?_⟩
  intro s t mem policy _ eq
  simp only [permitsLoad,Bool.and_eq_true] at ready
  obtain ⟨⟨⟨view,pos⟩,done⟩,refused⟩ := ready
  have data := eq.live view
  have key := eq.word pos
  dsimp only [perform]
  cases left : runOp policy s mem (InlineAccess.load fmt src index d) with
  | error msg =>
    cases right : runOp policy t mem (InlineAccess.load fmt src index d) with
    | error reason => exact .error
    | ok post =>
      obtain ⟨v,k,val,read,idx,_,again⟩ := sample right
      have conflict := again (dst := d) (data.trans read) (key.trans idx)
      rw [left] at conflict
      cases conflict
  | ok post =>
    obtain ⟨v,k,val,read,idx,rfl,again⟩ := sample left
    rw [again (dst := d) (data.symm.trans read) (key.symm.trans idx)]
    cases val with
    | none => exact .done (eq.widen refused)
    | some word => exact .done ((eq.set d (some (.word word))).widen done)

private def permitsDivision (m : Hidden) (positions : Positions) (q r : Nat) (x z : Arg) (y n : Nat) :=
  Visibility.argument m.visible x && Visibility.argument m.visible z &&
    ((m.reveal q).reveal r).covered (positions y) && m.covered (positions n)

private theorem Local.divide (ready : permitsDivision m positions q r x z y n) :
    Local m positions facts (.step (.divmod q r x z) y n) (.step (.divmod q r x z) y n) := by
  refine ⟨rfl,rfl,?_⟩
  intro s t mem policy _ eq
  simp only [permitsDivision,Bool.and_eq_true] at ready
  obtain ⟨⟨⟨a,b⟩,yes⟩,no⟩ := ready
  simp only [perform,runOp,eq.word a,eq.word b]
  cases readArg t x <;> cases readArg t z <;> try exact .error
  simp only [bind,Except.bind]
  split
  · exact .done (eq.widen no)
  · exact .done (((eq.set q _).set r _).widen yes)

private def checkSame (m : Hidden) (positions : Positions) (shape : Point) (op : Op) (y n : Nat) :
    Option (PLift (Local m positions shape (.step op y n) (.step op y n))) :=
  match op with
  | .divmod q r x z =>
    if h : permitsDivision m positions q r x z y n then some ⟨Local.divide h⟩ else none
  | .load d src index =>
    if h : permitsLoad m positions src index d y n then some ⟨Local.load (fmt := none) h⟩ else none
  | .byteLoad d src index fmt =>
    if h : permitsLoad m positions src index d y n then some ⟨Local.load (fmt := some fmt) h⟩ else none
  | op =>
    if h : ordinary (.step op y n) ∧ exposed (updated m op).visible op ∧ Covers positions (updated m op) (.step op y n) then
      some ⟨.same h.1 h.2.1 h.2.2⟩
    else none

theorem Local.guarded (ord : ordinary (.step op y n)) (hit : WordGuards.selected facts.worker facts.pc op)
    (same : Local m next facts (.step op y y) (.step op y y)) :
    Local m next facts (.step op y n) (.step op y y) := by
  refine ⟨ord,same.right,?_⟩
  intro s t mem policy known eq
  have redirected : perform (.step op y n) policy s mem = perform (.step op y y) policy s mem := by
    simp only [perform]
    cases run : runOp policy s mem op with
    | error _ => rfl
    | ok e => simp only [Except.map,known.guard hit run,↓reduceIte]
  rw [redirected]
  exact same.step known eq

def checkLocal (m : Hidden) (next : Positions) (shape : Point) (i j : Instr) : Option (PLift (Local m next shape i j)) :=
  match i, j with
  | .jump a,.jump b =>
    if same : a = b ∧ m.covered (next a) then some ⟨by rw [←same.1]; exact .jump same.2⟩ else none
  | .step (.set d x) y _, .jump dst =>
    if valid : y = dst ∧ Removed m (next y) shape d ∧ FrameOccupancy.Composition.WordOperand shape.shape.get x then
      some ⟨by rw [←valid.1]; exact .assign valid.2.1 valid.2.2⟩
    else none
  | .step op y n, other =>
    if h : other = .step op y n then (checkSame m next shape op y n).map fun v => ⟨by rw [h]; exact v.down⟩
    else if h : ordinary (.step op y n) ∧ other = .step op y y ∧ WordGuards.selected shape.worker shape.pc op then
      (checkSame m next shape op y y).map fun v => ⟨by rw [h.2.1]; exact .guarded h.1 h.2.2 v.down⟩
    else none
  | _,_ => none

end Vive.Compiler.Optimization
