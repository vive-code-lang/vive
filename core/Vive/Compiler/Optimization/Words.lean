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

@[macro_inline] private instance (test : Arg → Prop) [DecidablePred test] (op : Op) : Decidable (Requires test op) := by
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

/-- A folded word becomes an assignment after the discarded reads are justified. -/
@[inline] private def assignment? : Op → Option Op
  | .bin fn d a b => (foldBin fn a b).map (.set d)
  | .select fn d a b v w => (foldCmp fn a b).map fun take => .set d (if take then v else w)
  | .scalar d (.integer f (.lit a) (.lit b)) =>
    -- Reference gives u8 a distinct tag even when its bits fit a word.
    if f.dst == .octet then none else (f.eval a b).map (.set d ∘ .lit)
  | .countZeros side d (.lit x) => some (.set d (.lit (side.count x)))
  | _ => none

def reduce (op : Op) : Op := (assignment? op).getD op

private theorem assigned (good : Reads s op) (hit : assignment? op = some dst) :
    runOp policy s m dst = runOp policy s m op := by
  unfold assignment? at hit
  split at hit <;> try contradiction
  · obtain ⟨v,eq,rfl⟩ := Option.map_eq_some.mp hit
    obtain ⟨⟨_,x⟩,⟨_,y⟩⟩ := good
    have result := binary x y eq
    simp only [runOp,x,y,result,pure,Except.pure,bind,Except.bind]
  · obtain ⟨b,eq,rfl⟩ := Option.map_eq_some.mp hit
    obtain ⟨⟨_,x⟩,⟨_,y⟩⟩ := good
    have chosen := compare x y eq
    simp only [runOp,x,y,chosen,pure,Except.pure,bind,Except.bind]
  · split at hit <;> try contradiction
    rename_i word
    obtain ⟨v,eq,rfl⟩ := Option.map_eq_some.mp hit
    simp [runOp, scalarResult, readInteger, readArg, eq, integerValue, word, Except.bind]
  · cases hit
    rfl

theorem reduce_raw (raw : runOp policy s m op = .ok out) : runOp policy s m (reduce op) = .ok out := by
  unfold reduce
  cases hit : assignment? op
  · exact raw
  · exact (assigned (read raw) hit).trans raw

private def candidate? (facts : Point) (op : Op) (y n : Nat) : Option Instr :=
  match op with
  | .cmp fn a b =>
    match foldCmp fn a b with
    | some take => some (.jump (if take then y else n))
    | none => if y = n then some (.jump y) else none
  | .bin .mulHi d a b =>
    let cap := Intervals.bound facts.intervals.get
    let value := SSA.WordFacts.binKnown .mulHi (cap a) (cap b)
    if value.low == value.high then some (.step (.set d (.lit value.low)) y n)
    else (assignment? op).map (.step · y n)
  | _ => (assignment? op).map (.step · y n)

private theorem proposed (r : Reads s op) (bounds : Intervals.Holds facts.intervals.get s)
    (hit : candidate? facts op y n = some inst) :
    perform inst policy s m = perform (.step op y n) policy s m := by
  have scalar (result : (assignment? op).map (.step · y n) = some inst) :
      perform inst policy s m = perform (.step op y n) policy s m := by
    obtain ⟨_,eq,rfl⟩ := Option.map_eq_some.mp result
    simp only [perform,assigned r eq]
  unfold candidate? at hit
  split at hit
  · obtain ⟨⟨u,x⟩,⟨v,z⟩⟩ := r
    split at hit
    · rename_i eq
      have chosen := compare x z eq
      cases hit
      simp only [perform,runOp,x,z,chosen,pure,Except.pure,bind,Except.bind,Except.map]
    · split at hit <;> cases hit
      simp_all [perform,runOp,pure,Except.pure,bind,Except.bind,Except.map]
  · dsimp only at hit
    split at hit
    · rename_i eq
      obtain ⟨⟨u,x⟩,⟨v,z⟩⟩ := r
      have result := SSA.WordFacts.exact_of_eq (SSA.WordFacts.binary (bounds.read x) (bounds.read z) .mulHi)
        (beq_iff_eq.mp eq)
      cases hit
      simp only [perform,runOp,x,z,result,pure,Except.pure,bind,Except.bind,Except.map]
      rfl
    · exact scalar hit
  · exact scalar hit

private def keepsInput : Op → Instr → Bool
  | .bin _ _ (.reg i) (.lit _), .step (.set _ (.reg j)) ..
  | .bin _ _ (.lit _) (.reg i), .step (.set _ (.reg j)) .. => i == j
  | _,_ => false

private theorem preservedInput (same : keepsInput op next) (bounds : Intervals.Holds facts.intervals.get s)
    (hit : candidate? facts op y n = some next) :
    perform next policy s m = perform (.step op y n) policy s m := by
  unfold keepsInput at same
  split at same <;> try contradiction
  all_goals
    rename_i fn dst a b other j yy nn
    cases beq_iff_eq.mp same
    first
    | cases got : readArg s (.reg a) with
      | error _ => simp only [perform,runOp,got,bind,Except.bind,Except.map]
      | ok _ => exact proposed ⟨⟨_,got⟩,⟨_,rfl⟩⟩ bounds hit
    | cases got : readArg s (.reg b) with
      | error _ =>
        have lit : readArg s (.lit a) = .ok a := rfl
        simp only [perform,runOp,lit,got,bind,Except.bind,Except.map]
      | ok _ => exact proposed ⟨⟨_,rfl⟩,⟨_,got⟩⟩ bounds hit

private def typed (facts : Point) : DecidablePred (WordOperand facts.shape.get)
  | .lit _ => isTrue trivial
  | arg => inferInstanceAs (Decidable (WordOperand facts.shape.get arg))

/-- Only a replacement that discards a register read needs the frame shape. -/
private def fold (facts : Point) (op : Op) (y n : Nat) : Instr :=
  letI : DecidablePred (WordOperand facts.shape.get) := typed facts
  match candidate? facts op y n with
  | none => .step op y n
  | some next => if Requires (WordOperand facts.shape.get) op ∨ keepsInput op next then next else .step op y n

private theorem folded (seen : Matches rs args facts.shape.get s) (bounds : Intervals.Holds facts.intervals.get s) :
    perform (fold facts op y n) policy s m = perform (.step op y n) policy s m := by
  unfold fold
  split <;> try rfl
  rename_i next hit
  split <;> try rfl
  rename_i allowed
  rcases allowed with typed|retained
  · exact proposed (ready seen typed) bounds hit
  · exact preservedInput retained bounds hit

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

def redirect (aliases : Homes.Facts) (op : Op) :=
  Homes.mapScalars (Homes.register aliases) (substitute (Homes.original aliases) op)

theorem redirected (held : Homes.Holds aliases s) :
    (perform (.step (redirect aliases op) y n) policy s m).toOption =
    (perform (.step op y n) policy s m).toOption := by
  have map (result : Result Effect) (f : Effect → After) :
      (result.map f).toOption = result.toOption.map f := by cases result <;> rfl
  simp only [perform,redirect,map,Homes.run_mapScalars (fun _ => Homes.original_register held),substituted held]

def normalized (facts : Point) (i : Instr) : Instr :=
  match i with
  | .step op y n => route <| fold facts (redirect facts.copies.get op) y n
  | _ => i

/-- Ill-typed scalar reads can name a different slot in the error text.
    Both frames must still take the same transition or both fail. -/
def Equivalent (facts : Point) (i j : Instr) :=
  ∀ {s policy m}, Holds facts s → (perform i policy s m).toOption = (perform j policy s m).toOption

theorem normalize (h : Holds facts s) :
    (perform (normalized facts i) policy s m).toOption = (perform i policy s m).toOption := by
  obtain ⟨⟨_,seen⟩,aliases,_,_,bounds⟩ := h
  cases i <;> try rfl
  case step op y n =>
    dsimp only [normalized]
    rw [routed,folded seen bounds]
    exact redirected aliases

theorem Paired.results (both : Paired rel a b) (left : x.toOption = a.toOption) (right : y.toOption = b.toOption) :
    Paired rel x y := by
  cases both <;> cases x <;> cases y <;> cases left <;> cases right
  · exact .error
  · exact .done (by assumption)

theorem Local.rewrite (h : Local m positions facts j k) (ord : ordinary i) (eq : Equivalent facts i j) :
    Local m positions facts i k :=
  ⟨ord,h.right,fun known slots => (h.step known slots).results (eq known) rfl⟩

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
