-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Local
import Vive.Analysis.WordFacts.Folding
import Vive.Core.Reference.Refusal

/-! Validate substituted word operands and folded instructions by reducing
both sides in the facts of the reached source frame. The independent
copy analysis invalidates a fact when either home is written. -/

namespace Vive.Compiler.Optimization
open Core Reference FrameOccupancy.Composition Correspondence.Frame
open Analysis.WordFacts (foldBin foldCmp folded_word folded_branch)
variable {facts : Point}

def substitute (f : Arg → Arg) : Op → Op
  | .fromWords d xs => .fromWords d (xs.map f)
  | op => Homes.mapReads f op

theorem substituted (held : Homes.Holds aliases s) :
    runOp policy s mem (substitute (Homes.original aliases) op) = runOp policy s mem op := by
  have arg a := (Homes.original_reads held a).1
  unfold substitute
  split
  · rename_i d xs
    have list (xs : List Arg) : (xs.map (Homes.original aliases)).mapM (readArg s) = xs.mapM (readArg s) := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons,List.mapM_cons,arg,ih]
    simp only [runOp, List.length_map, List.mapM_toArray, list]
  · exact Homes.run_mapReads arg (fun a => (Homes.original_reads held a).2)

private theorem binary (x : readArg s a = .ok u) (y : readArg s b = .ok v) (eq : foldBin fn a b = some r) :
    readArg s r = .ok (fn.eval u v) := by
  have hit := folded_word (read := fun a => (readArg s a).toOption) (fun _ => rfl)
    (congrArg Except.toOption x) (congrArg Except.toOption y) eq
  cases h : readArg s r <;> simp_all [Except.toOption]

theorem compare (x : readArg s a = .ok u) (y : readArg s b = .ok v) (eq : foldCmp fn a b = some r) :
    fn.eval u v = r :=
  folded_branch (read := fun a => (readArg s a).toOption) (fun _ => rfl)
    (congrArg Except.toOption x) (congrArg Except.toOption y) eq

private def Requires (test : Arg → Prop) : Op → Prop
  | .bin _ _ a b | .select _ _ a b .. | .cmp _ a b => test a ∧ test b
  | _ => True

private instance (test : Arg → Prop) [DecidablePred test] (op : Op) : Decidable (Requires test op) := by
  unfold Requires
  split <;> infer_instance

private abbrev Reads (s : Slots) := Requires (fun a => ∃ w, readArg s a = .ok w)

private theorem ready (shape : Matches rs args row s) (h : Requires (WordOperand row) op) : Reads s op := by
  unfold Reads Requires
  split <;> first | exact trivial | exact ⟨shape.word h.1,shape.word h.2⟩

private theorem read (raw : runOp policy s m op = .ok out) : Reads s op := by
  unfold Reads Requires
  split <;> try exact trivial
  all_goals
    obtain ⟨u,x,next⟩ := Result.bind_ok raw
    obtain ⟨v,y,_⟩ := Result.bind_ok next
    exact ⟨⟨u,x⟩,⟨v,y⟩⟩

/-- The operation replacing a folded scalar value. The reduction is valid
once the discarded operands are known to contain words. -/
def reduce (op : Op) : Op :=
  match op with
  | .bin fn d a b => match foldBin fn a b with
    | some v => .set d v
    | none => op
  | .select fn d a b v w => match foldCmp fn a b with
    | some take => .set d (if take then v else w)
    | none => op
  | .countZeros side d (.lit x) => .set d (.lit (side.count x))
  | _ => op

private theorem reduced (good : Reads s op) : runOp policy s m (reduce op) = runOp policy s m op := by
  unfold reduce
  split <;> try rfl
  all_goals
    split <;> try rfl
    rename_i hit
    obtain ⟨⟨u,x⟩,⟨v,y⟩⟩ := good
    first
    | have result := binary x y hit
      simp only [runOp,x,y,result,pure,Except.pure,bind,Except.bind]
    | have chosen := compare x y hit
      simp only [runOp,x,y,chosen,pure,Except.pure,bind,Except.bind]

theorem reduce_raw (raw : runOp policy s m op = .ok out) : runOp policy s m (reduce op) = .ok out :=
  (reduced (read raw)).trans raw

private def fold (facts : Point) (op : Op) (y n : Nat) : Instr :=
  if Requires (WordOperand facts.shape.get) op then
    match op with
    | .cmp fn a b =>
      match foldCmp fn a b with
      | some take => .jump (if take then y else n)
      | none => if y = n then .jump y else .step op y n
    | .bin .mulHi d a b =>
      let cap := Intervals.bound facts.intervals.get
      let value := SSA.WordFacts.binKnown .mulHi (cap a) (cap b)
      if value.low == value.high then .step (.set d (.lit value.low)) y n else .step (reduce op) y n
    | _ => .step (reduce op) y n
  else .step op y n

private theorem folded (seen : Matches rs args facts.shape.get s) (bounds : Intervals.Holds facts.intervals.get s) :
    perform (fold facts op y n) policy s m = perform (.step op y n) policy s m := by
  unfold fold
  split <;> try rfl
  rename_i h
  have r := ready seen h
  split
  · obtain ⟨⟨u,x⟩,⟨v,z⟩⟩ := r
    split
    · rename_i hit
      have chosen := compare x z hit
      simp only [perform,runOp,x,z,chosen,pure,Except.pure,bind,Except.bind,Except.map]
    · split <;> simp_all [perform,runOp,pure,Except.pure,bind,Except.bind,Except.map]
  · dsimp only
    split
    · rename_i eq
      obtain ⟨⟨u,x⟩,⟨v,z⟩⟩ := r
      have result := SSA.WordFacts.exact_of_eq (SSA.WordFacts.binary (bounds.read x) (bounds.read z) .mulHi)
        (beq_iff_eq.mp eq)
      simp only [perform,runOp,x,z,result,pure,Except.pure,bind,Except.bind,Except.map]
      rfl
    · simp only [perform,reduced r]
  · simp only [perform,reduced r]

/-- A guaranteed-success operation ignores its syntactic refusal target. -/
private def route : Instr → Instr
  | .step op y n => .step op y (if op.canTakeFailure then n else y)
  | i => i

private theorem routed : perform (route i) policy s m = perform i policy s m := by
  cases i <;> try rfl
  case step op y n =>
    dsimp only [route,perform]
    cases h : runOp policy s m op with
    | error => rfl
    | ok v =>
      rcases runOp_outcome h with taken | fallible <;> simp [Except.map, *]

def normalized (facts : Point) (i : Instr) : Instr :=
  match i with
  | .step op y n => route <| fold facts (substitute (Homes.original facts.copies.get) op) y n
  | _ => i

theorem normalize (h : Holds facts s) :
    perform (normalized facts i) policy s m = perform i policy s m := by
  obtain ⟨⟨_,seen⟩,aliases,_,_,bounds⟩ := h
  cases i <;> try rfl
  case step op y n =>
    dsimp only [normalized]
    rw [routed,folded seen bounds]
    simp only [perform,substituted aliases]

def Equivalent (facts : Point) (i j : Instr) :=
  ∀ {s policy m}, Holds facts s → perform i policy s m = perform j policy s m

theorem Local.rewrite (h : Local m positions facts j k) (ord : ordinary i) (eq : Equivalent facts i j) :
    Local m positions facts i k := by
  refine ⟨ord,h.right,?_⟩
  intro _ _ _ _ known slots
  rw [eq known]
  exact h.step known slots

/-- First compare the instruction directly. This keeps the copy analysis
lazy for bodies whose operations are already identical after projection. -/
def checkCanonical (m : Hidden) (positions : Positions) (facts : Point) (canonical : Instr → Instr)
    (correct : ∀ i, Equivalent facts i (canonical i)) (i j : Instr) : Option (PLift (Local m positions facts i j)) := do
  if let some h := checkLocal m positions facts i j then return h
  if ord : ordinary i then
    let source := canonical i
    if let some h := checkLocal m positions facts source j then return ⟨h.down.rewrite ord (correct i)⟩
    if same : source = canonical j then
      let h ← checkLocal m positions facts j j
      return ⟨h.down.rewrite ord (fun known => by rw [correct i known,correct j known,←same])⟩
  none

end Vive.Compiler.Optimization
