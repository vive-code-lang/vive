import Colang.Activation

/-! Closed procedures exercise private scalar locals through the shared checker,
    erasure and instruction machine. The observations include every returned
    word, plus any unconsumed private locals or suspended activations. -/
namespace Colang.Activation.Examples

open Language

private abbrev Proc := Language.Proc System.Ctx Op Nat
private abbrev Instr := Language.Instr Op Nat

private def vacant (n : Nat) : System.Ctx := List.replicate n .vacant
private def words (n : Nat) : System.Ctx := List.replicate n .word

private def setWords (values : List UInt64) : List (System.Ctx × Instr) :=
  values.zipIdx.map fun (v, i) =>
    (words i ++ vacant (values.length - i), .prim (.system (.set i (.lit v))) (i+1) (i+1))

/-- The five words are the depth, sum of restored depths, successful entry
    probes, temporary word and the cookie recovered by the outermost caller. -/
private def caller (depth : UInt64) : Proc :=
  let live := words 5
  ⟨vacant 5, (live, live), setWords [depth, 0, 0, 0, 0] ++ [
    (live, .prim (.push (.lit 7)) 6 6),
    (live, .call 5 1 7 9),
    (live, .prim (.pop 4) 8 11),
    (live, .ret true),
    (live, .prim (.pop 4) 10 11),
    (live, .ret false),
    (live, .prim (.system (.set 4 (.lit 999))) 10 10)]⟩

/-- Every activation attempts to read a caller local at entry. The leaf leaves
    99 in its own frame and chooses the return outcome. Both continuations add
    their saved depth to the sum before propagating that outcome. -/
private def countBack : Proc :=
  let live := words 5
  let addBack := Op.system (.bin .add 1 (.reg 1) (.reg 3))
  ⟨live, (live, live), [
    (live, .prim (.pop 3) 1 2),
    (live, .prim (.system (.bin .add 2 (.reg 2) (.lit 1))) 2 2),
    (live, .prim (.system (.test .eq (.reg 0) (.lit 0))) 9 3),
    (live, .prim (.push (.reg 0)) 4 4),
    (live, .prim (.system (.bin .sub 0 (.reg 0) (.lit 1))) 5 5),
    (live, .call 5 1 6 11),
    (live, .prim (.pop 3) 7 13),
    (live, .prim addBack 8 8),
    (live, .ret true),
    (live, .prim (.push (.lit 99)) 10 10),
    (live, .branch 8 14),
    (live, .prim (.pop 3) 12 13),
    (live, .prim addBack 14 14),
    (live, .prim (.system (.set 2 (.lit 999))) 14 14),
    (live, .ret false)]⟩

def recursive (depth : UInt64) : Source := [caller depth, countBack]

private def turn (branch : Bool) (path : List Bool := []) : Turn Bool :=
  { branch, path, env := true }

private def observe (p : Source) (slots : Nat) (schedule : List (Turn Bool)) :
    Option (Bool × List UInt64 × List UInt64 × List (List UInt64)) := do
  let (m, _) ← run runtime (image p) (.active 0 0 (initial slots)) () schedule
  let (ok, s) ← m.result?
  let values ← (List.range slots).mapM (System.getWord? s.rows)
  return (ok, values, s.locals, s.sealed)

private def recursiveCase (depth : Nat) (ok : Bool) : Bool :=
  let p := recursive depth.toUInt64
  let turns := List.replicate (50 + 20*depth) (turn ok)
  check p && (observe p 5 turns == some (ok,
    [0, (depth * (depth + 1) / 2).toUInt64, 0, depth.toUInt64, 7], [], []))

#guard (List.range 9).all fun n => recursiveCase n true && recursiveCase n false

/-- The root returns while 88 is still private. Both public exits are empty. -/
def rootReturn (ok : Bool) : Source :=
  [⟨[], ([], []), [([], .prim (.push (.lit 88)) 1 1), ([], .ret ok)]⟩]

#guard [true, false].all fun ok =>
  check (rootReturn ok) && observe (rootReturn ok) 0 (List.replicate 3 (turn true)) ==
    some (ok, [], [], [])

/-- A single closed procedure pushes 7 and calls itself. -/
def dive : Source :=
  [⟨[], ([], []), [([], .prim (.push (.lit 7)) 1 1), ([], .call 0 0 0 0)]⟩]

theorem dive_checked : check dive = true := rfl

/-- Each enclosing caller has one private word and one pending call. -/
def underFrames : Nat → Machine State Cut → Machine State Cut
  | 0, child => child
  | n+1, child => underFrames n (.calling 0 0 0 (.call 0) ⟨[], [7], []⟩ child)

private theorem underFrames_step (n : Nat) (e : Turn Bool) {m m' : Machine State Cut}
    (active : m.result? = none) (one : step runtime (image dive) e m () = some (m', ())) :
    step runtime (image dive) e (underFrames n m) () = some (underFrames n m', ()) := by
  induction n generalizing m m' with
  | zero => exact one
  | succ n ih =>
    apply ih rfl
    rw [pending_call _ _ _ _ _ _ _ _ active, one]
    rfl

private theorem dive_from (n k : Nat) (ts : List (Turn Bool)) (len : ts.length = 2*n) :
    run runtime (image dive) (underFrames k (.active 0 0 (initial 0))) () ts =
      some (underFrames (n+k) (.active 0 0 (initial 0)), ()) := by
  induction n generalizing k ts with
  | zero =>
    obtain rfl : ts = [] := List.length_eq_zero_iff.mp (by simpa using len)
    simp [run]
  | succ n ih =>
    match ts with
    | [] | [_] => simp at len; omega
    | e :: f :: rest =>
      have shorter : rest.length = 2*n := by simp only [List.length_cons] at len; omega
      let start : Machine State Cut := .active 0 0 (initial 0)
      let pushed : Machine State Cut := .active 0 1 ⟨[], [7], []⟩
      have push := underFrames_step k e (m := start) (m' := pushed) rfl rfl
      have call := underFrames_step k f (m := pushed) (m' := underFrames 1 start) rfl rfl
      change run runtime (image dive) (underFrames k start) () (e :: f :: rest) = _
      rw [run, push]
      change run runtime (image dive) (underFrames k pushed) () (f :: rest) = _
      rw [run, call]
      change run runtime (image dive) (underFrames (k+1) start) () rest = _
      rw [show n + 1 + k = n + (k+1) by omega]
      exact ih (k+1) rest shorter

/-- After exactly two turns per level, there are `n` suspended callers and a
    fresh empty child. This holds for every choice of turns at every depth. -/
theorem dive_depth (n : Nat) (ts : List (Turn Bool)) (len : ts.length = 2*n) :
    run runtime (image dive) (.active 0 0 (initial 0)) () ts =
      some (underFrames n (.active 0 0 (initial 0)), ()) := by
  simpa [underFrames] using dive_from n 0 ts len

/-- A child probes its frame before adding a local that it leaves behind on
    return. Its first public word records any value revealed by the probe. -/
private def probe (width : Nat) (value : UInt64) : Proc :=
  let live := words width
  ⟨live, (live, live), [
    (live, .prim (.pop 0) 1 1), (live, .prim (.push (.lit value)) 2 2),
    (live, .ret true)]⟩

private def forkCaller : Proc :=
  let live := words 3
  ⟨vacant 3, (live, live), setWords [0, 0, 0] ++ [
    (live, .prim (.push (.lit 7)) 4 4), (live, .fork 1 1 2 5 7),
    (live, .prim (.pop 2) 6 7), (live, .ret true), (live, .ret false)]⟩

def siblings : Source := [forkCaller, probe 1 41, probe 2 73]

private def alternating (first : Bool) : List (Turn Bool) :=
  (List.range 40).map fun i => turn true [if i % 2 = 0 then first else !first]

#guard check siblings
#guard [true, false].all fun first =>
  observe siblings 3 (alternating first) == some (true, [0, 0, 7], [], [])

/-- The left outer worker carries the root's sealed continuation through
    another fork. Each parent recovers its own cookie when its children join. -/
def nestedFork : Source :=
  let allWords := words 5
  let outer : Proc := ⟨vacant 5, (allWords, allWords), setWords [0, 0, 0, 0, 0] ++ [
    (allWords, .prim (.push (.lit 7)) 6 6), (allWords, .fork 3 1 2 7 9),
    (allWords, .prim (.pop 4) 8 9), (allWords, .ret true), (allWords, .ret false)]⟩
  let childWords := words 3
  let inner : Proc := ⟨childWords, (childWords, childWords), [
    (childWords, .prim (.push (.lit 13)) 1 1), (childWords, .fork 1 3 4 2 5),
    (childWords, .prim (.pop 2) 3 5), (childWords, .prim (.push (.lit 55)) 4 4),
    (childWords, .ret true), (childWords, .ret false)]⟩
  [outer, inner, probe 2 91, probe 1 41, probe 2 73]

private def nestedTurns (first : Bool) : List (Turn Bool) :=
  (List.range 80).map fun i =>
    turn true [if i % 2 = 0 then first else !first, decide (i / 2 % 2 = 0)]

#guard check nestedFork
#guard [true, false].all fun first =>
  observe nestedFork 5 (nestedTurns first) == some (true, [0, 0, 13, 0, 7], [], [])

/-- The intermediary leaves 42 in its private frame before a tail call. The
    target probes, leaves 99 in its own frame, and returns to the first caller. -/
def tailReplacement : Source :=
  let live := words 2
  let outer : Proc := ⟨vacant 2, (live, live), setWords [0, 0] ++ [
    (live, .prim (.push (.lit 7)) 3 3), (live, .call 2 1 4 6),
    (live, .prim (.pop 1) 5 6), (live, .ret true), (live, .ret false)]⟩
  let middle : Proc := ⟨live, (live, live), [
    (live, .prim (.push (.lit 42)) 1 1), (live, .tail 2)]⟩
  [outer, middle, probe 2 99]

#guard check tailReplacement
#guard observe tailReplacement 2 (List.replicate 40 (turn true)) ==
  some (true, [0, 7], [], [])

/-- PC 3 is outside the source body. Lowering appends a tail stub there.
    Jumping straight to it skips the discard and exposes 7 to the target. -/
def jumpIntoStub : Source :=
  let empty := vacant 1
  let full := words 1
  let attacker : Proc := ⟨empty, (full, full), [
    (empty, .prim (.push (.lit 7)) 1 1), (empty, .jump 3), (empty, .tail 1)]⟩
  let target : Proc := ⟨empty, (full, full), [
    (empty, .prim (.pop 0) 2 1), (empty, .prim (.system (.set 0 (.lit 0))) 2 2),
    (full, .ret true)]⟩
  [attacker, target]

#guard Language.check rules (lower jumpIntoStub)
#guard observe jumpIntoStub 1 (List.replicate 10 (turn true)) == some (true, [7], [], [])
#guard !check jumpIntoStub

end Colang.Activation.Examples
