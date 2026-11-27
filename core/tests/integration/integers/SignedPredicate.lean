-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Reference.Machine
import Init.Data.UInt.Bitwise

open Vive.Core Vive.Core.IR

namespace SignedPredicate

private def bias : UInt64 := 9223372036854775808

/-- Independent mathematical reading of a word as a signed two's-complement integer. -/
private def signedWord (x : UInt64) : Int :=
  if x.toNat < 2^63 then x.toNat else (x.toNat : Int) - 2^64

private theorem shiftedOrderKey (x : UInt64) :
    ((Bin.eval .xor x bias).toNat : Int) = signedWord x + 2^63 := by
  have bound := x.toNat_lt
  have rem : (x.toNat ^^^ 2^63) % 2^63 = x.toNat % 2^63 := by
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have quot : (x.toNat ^^^ 2^63) / 2^63 = (x.toNat / 2^63) ^^^ 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_self (by decide : 0 < (2:Nat)^63)]
  have split := Nat.mod_add_div (x.toNat ^^^ 2^63) (2^63)
  change (((x ^^^ bias).toNat : Nat) : Int) = _
  rw [UInt64.toNat_xor, show bias.toNat = 2^63 by decide]
  unfold signedWord
  by_cases low : x.toNat < 2^63
  · rw [if_pos low]
    rw [Nat.div_eq_of_lt low, show (0 : Nat) ^^^ 1 = 1 by decide] at quot
    rw [rem, quot, Nat.mod_eq_of_lt low] at split
    omega
  · rw [if_neg low]
    have half : x.toNat / 2^63 = 1 := by omega
    rw [half, show (1 : Nat) ^^^ 1 = 0 by decide] at quot
    rw [rem, quot] at split
    have rebuild := Nat.mod_add_div x.toNat (2^63)
    rw [half] at rebuild
    omega

private theorem signedGreater (a b : UInt64) :
    Cmp.eval .lt (Bin.eval .xor b bias) (Bin.eval .xor a bias) =
      decide (signedWord b < signedWord a) := by
  unfold Cmp.eval
  apply decide_eq_decide.mpr
  rw [UInt64.lt_iff_toNat_lt, ← Int.ofNat_lt, shiftedOrderKey, shiftedOrderKey]
  omega

/-- Denotation of the scalar slice that this pilot admits. No unknown operands,
    opcodes or executable holes. `choose` is used for selection and control flow. -/
private inductive Word where
  | a | b | lit (n : UInt64)
  | xor (x y : Word)
  | choose (x y yes no : Word)
  deriving DecidableEq, Repr

private def Word.eval (a b : UInt64) : Word → UInt64
  | .a => a
  | .b => b
  | .lit n => n
  | .xor x y => Bin.eval .xor (eval a b x) (eval a b y)
  | .choose x y yes no =>
    if Cmp.eval .lt (eval a b x) (eval a b y) then eval a b yes else eval a b no

private def specification (yes no : UInt64) : Word :=
  .choose (.xor .b (.lit bias)) (.xor .a (.lit bias)) (.lit yes) (.lit no)

private theorem certifiedProjection (w : Word) (yes no : UInt64) (h : w = specification yes no)
    (a b : UInt64) : w.eval a b = if signedWord b < signedWord a then yes else no := by
  subst w
  simp only [specification, Word.eval, signedGreater, decide_eq_true_eq]

#print axioms certifiedProjection

/-- A witness comes from an actual lookup in the checked export (or its
    shared callee), not from looking for an opcode in rendered IR. -/
private inductive PredicateSite where
  | branch (proc : CheckedProc) (pc : Nat) (x y : Arg) (yes no : Nat)
      (found : proc.code[pc]? = some (.step (.cmp .lt x y) yes no))
  | select (proc : CheckedProc) (pc dst : Nat) (x y onTrue onFalse : Arg) (yes no : Nat)
      (found : proc.code[pc]? = some (.step (.select .lt dst x y onTrue onFalse) yes no))

private def PredicateSite.isBranch : PredicateSite → Bool
  | .branch .. => true
  | .select .. => false

open Reference.Machine in
/-- One witnessed predicate step, for every input word and machine context.
    The operands must actually resolve to the projected biased values. A
    select only requires the taken operand to be readable, in the old slots. -/
private def PredicateSite.ReferenceStep (site : PredicateSite) : Prop :=
  ∀ (p : Checked) (policy : RunPolicy) (stack : List Continuation) (mem : Reference.Memory)
    (slots : Reference.Slots) (a b : UInt64),
    match site with
    | .branch q pc x y yes no _ =>
      Reference.readArg slots x = .ok (Bin.eval .xor b bias) →
      Reference.readArg slots y = .ok (Bin.eval .xor a bias) →
      advance p policy ⟨q, pc, slots⟩ stack mem =
        .ok (.next ⟨q, if signedWord b < signedWord a then yes else no, slots⟩ stack mem)
    | .select q pc dst x y onTrue onFalse yes _ _ =>
      Reference.readArg slots x = .ok (Bin.eval .xor b bias) →
      Reference.readArg slots y = .ok (Bin.eval .xor a bias) →
      ∀ value : UInt64,
      Reference.readArg slots (if signedWord b < signedWord a then onTrue else onFalse) = .ok value →
      advance p policy ⟨q, pc, slots⟩ stack mem =
        .ok (.next ⟨q, yes, slots.set! dst (some (.word value))⟩ stack mem)

open Reference.Machine in
private theorem PredicateSite.referenceStep (site : PredicateSite) : site.ReferenceStep := by
  cases site with
  | branch q pc x y yes no found =>
    intro p policy stack mem slots a b left right
    simp [advance, found, Reference.runOp, left, right, bind, Except.bind, pure, Except.pure,
      signedGreater]
  | select q pc dst x y onTrue onFalse yes no found =>
    intro p policy stack mem slots a b left right value taken
    simp [advance, found, Reference.runOp, left, right, bind, Except.bind, pure, Except.pure,
      signedGreater, taken]

#print axioms PredicateSite.referenceStep

private structure Frame where
  output : Word
  sites : List PredicateSite := []
  calls : Nat := 0

private structure Certificate where
  expression : Word
  onTrue : UInt64
  onFalse : UInt64
  site : PredicateSite
  reference : site.ReferenceStep
  correct : ∀ a b, expression.eval a b = if signedWord b < signedWord a then onTrue else onFalse

private abbrev Slots := Array (Option Word)

private def slot (s : Slots) (i : Nat) : Result Word :=
  ((s[i]?).join).elim (.error s!"unbound projected slot {i}") .ok

private def arg (s : Slots) : Arg → Result Word
  | .reg i => slot s i
  | .lit n => pure (.lit n)

private def wordFrame (p : CheckedProc) : Result Nat := do
  let d := p.decl
  unless d.params.isEmpty && d.nativeLeaf.isNone && d.args.length == 3 &&
      d.slots.all (fun s => s.ty.intDomain? == some IntDomain.word && s.brand.isNone) do
    throw s!"unsupported scalar frame {d.name}"
  let [(out,i)] := vacantParams d.args.zipIdx | throw "expected one result"
  unless d.isFreshSuccessResult out do throw "expected a fresh success result"
  return i

/-- An incoming formal carries the same value for the whole scalar slice.
    This also makes retained inputs across a shared call unambiguous. -/
private def checkWrite (p : CheckedProc) (s : Slots) (i : Nat) : Result Unit := do
  unless i < s.size && !(p.decl.args[i]?.any (·.live)) do
    throw s!"unsupported write to slot {i} in {p.decl.name}"

private def writeSlot (p : CheckedProc) (s : Slots) (i : Nat) (v : Option Word) : Result Slots := do
  checkWrite p s i
  return s.set! i v

private def callBindings (s : Slots) (args : List Slot) (actuals : List Nat) : Result (List (Option Word)) := do
  unless actuals.length == 3 && actuals.eraseDups.length == 3 do throw "unsupported call overlap"
  (args.zip actuals).mapM fun (f,j) =>
    if f.live then some <$> slot s j
    else if s[j]? == some none then pure none
    else throw "expected a vacant call result"

/-- Read the resolved frames from the actual export, following both comparison edges.
    This is a checked experiment driver, not a verified implementation of Reference. -/
private def project (program : Checked) (proc : CheckedProc) (output pc fuel : Nat)
    (s : Slots) : Result Frame := do
  match fuel with
  | 0 => throw "signed projection exhausted its finite frame bound"
  | fuel+1 =>
    let next := fun dst state => project program proc output dst fuel state
    let some located := proc.code[pc]?.attach | throw s!"missing checked instruction at {pc}"
    match located with
    | ⟨.ret true, _⟩ => return {output := ← slot s output}
    | ⟨.jump dst, _⟩ => next dst s
    | ⟨.step (.set dst x) yes _, _⟩ => next yes (← writeSlot proc s dst (some (← arg s x)))
    | ⟨.step (.clear dst) yes _, _⟩ => next yes (← writeSlot proc s dst none)
    | ⟨.step (.bin .xor dst x y) yes _, _⟩ =>
      next yes (← writeSlot proc s dst (some (.xor (← arg s x) (← arg s y))))
    | ⟨.step (.select .lt dst x y a b) yes no, found⟩ =>
      let selected := Word.choose (← arg s x) (← arg s y) (← arg s a) (← arg s b)
      let tail ← next yes (← writeSlot proc s dst (some selected))
      return {tail with sites := .select proc pc dst x y a b yes no (Option.mem_def.mp found) :: tail.sites}
    | ⟨.step (.cmp .lt x y) yes no, found⟩ =>
      let t ← next yes s
      let f ← next no s
      return ⟨.choose (← arg s x) (← arg s y) t.output f.output,
        .branch proc pc x y yes no (Option.mem_def.mp found) :: (t.sites ++ f.sites), t.calls + f.calls⟩
    | ⟨.step (.call name [] actuals []) yes _, _⟩ =>
      let p ← program.procedure name
      let i ← wordFrame p
      let bindings ← callBindings s p.decl.args actuals
      let locals := Array.replicate p.decl.locals.length none
      let callee ← project program p i 0 fuel (bindings.toArray ++ locals)
      let returned ← (p.decl.args.zip actuals).foldlM (init := s) fun state (f,j) =>
        if !f.live then writeSlot proc state j (some callee.output)
        else if p.decl.liveOnExit true f then pure state else writeSlot proc state j none
      let tail ← next yes returned
      unless callee.calls == 0 && callee.sites.length == 1 &&
          tail.output == callee.output do
        throw "shared comparison must supply the exported result"
      return ⟨tail.output, callee.sites ++ tail.sites, callee.calls + tail.calls + 1⟩
    | ⟨ins, _⟩ => throw s!"unsupported checked instruction in {proc.decl.name} at {pc}: {repr ins}"
termination_by fuel

private def image (a b : UInt64) (s : Slots) : Reference.Slots :=
  s.map (Option.map (fun w => Reference.Value.word (w.eval a b)))

private theorem imageSet (s : Slots) (dst : Nat) (v : Option Word) (a b : UInt64) :
    image a b (s.setIfInBounds dst v) =
      (image a b s).setIfInBounds dst (v.map (fun w => Reference.Value.word (w.eval a b))) := by
  simp [image]

private theorem imageRead {s : Slots} {x : Arg} {w : Word} (read : arg s x = .ok w)
    (a b : UInt64) : Reference.readArg (image a b s) x = .ok (w.eval a b) := by
  cases x with
  | lit n =>
    have eq : Word.lit n = w := by simpa [arg, pure, Except.pure] using read
    subst w
    rfl
  | reg i =>
    cases stored : s[i]? with
    | none => simp [arg, slot, stored] at read
    | some entry =>
      cases entry with
      | none => simp [arg, slot, stored] at read
      | some u =>
        have eq : u = w := by simpa [arg, slot, stored] using read
        subst w
        simp [image, Reference.readArg, Reference.liveAt, stored, bind, Except.bind, pure, Except.pure]

private def resolved (s : Slots) (x : Arg) : Result {w // arg s x = .ok w} :=
  match arg s x with
  | .ok w => .ok ⟨w,rfl⟩
  | .error msg => .error msg

open Reference.Machine in
private structure InlineRun (q : CheckedProc) (out pc fuel : Nat) (s : Slots) where
  expression : Word
  exitSlots : UInt64 → UInt64 → Reference.Slots
  straightReads : Option (List (Nat × Word))
  joined : Bool
  run : ∀ p policy mem a b, exec p policy fuel ⟨q, pc, image a b s⟩ [] mem =
    .ok (.returned true (exitSlots a b), mem)
  readOutput : ∀ a b, Reference.readArg (exitSlots a b) (.reg out) = .ok (expression.eval a b)

open Reference.Machine in
private def InlineRun.prepend (tail : InlineRun q out to fuel updated)
    (step : ∀ p policy mem a b, advance p policy ⟨q, pc, image a b s⟩ [] mem =
      .ok (.next ⟨q, to, image a b updated⟩ [] mem)) :
    InlineRun q out pc (fuel+1) s :=
  ⟨tail.expression, tail.exitSlots, tail.straightReads, tail.joined,
    fun p policy mem a b => by simp [exec, step, bind, Except.bind, tail.run], tail.readOutput⟩

open Reference.Machine in
/-- A bounded successful path and its return observation, proved directly on
    checked instruction lookup, for all interpretations of the two inputs. -/
private def projectInline (q : CheckedProc) (out pc fuel : Nat) (seen : List Nat) (s : Slots) :
    Result (InlineRun q out pc fuel s) := do
  match fuel with
  | 0 => throw "inline proof exhausted its finite frame bound"
  | fuel+1 =>
    if seen.contains pc then throw s!"cycle in checked inline path at {pc}"
    let follow := fun dst state => projectInline q out dst fuel (pc :: seen) state
    let some located := q.code[pc]?.attach | throw "inline proof reached a missing instruction"
    match located with
    | ⟨.ret true, found⟩ =>
      let ⟨w, read⟩ ← resolved s (.reg out)
      return ⟨w, fun a b => image a b s, some [], false, fun _ _ _ _ _ => by
        simp [exec, advance, Option.mem_def.mp found, bind, Except.bind, pure, Except.pure],
        imageRead read⟩
    | ⟨.jump to, found⟩ =>
      let tail ← follow to s
      return tail.prepend fun _ _ _ _ _ => by simp [advance, Option.mem_def.mp found, pure, Except.pure]
    | ⟨.step (.clear dst) to _, found⟩ =>
      checkWrite q s dst
      let tail ← follow to (s.set! dst none)
      return tail.prepend fun _ _ _ _ _ => by
        simp [advance, Option.mem_def.mp found, Reference.runOp, imageSet, bind, Except.bind, pure, Except.pure]
    | ⟨.step (.set dst x) to _, found⟩ =>
      let ⟨u, reads⟩ ← resolved s x
      checkWrite q s dst
      let tail ← follow to (s.set! dst (some u))
      let linked := tail.prepend (pc := pc) (s := s) fun _ _ _ a b => by
        simp [advance, Option.mem_def.mp found, Reference.runOp, imageRead reads a b, imageSet,
          bind, Except.bind, pure, Except.pure]
      return match x with
      | .reg _ => {linked with straightReads := linked.straightReads.map ((pc,u) :: ·)}
      | .lit _ => linked
    | ⟨.step (.bin .xor dst x y) to _, found⟩ =>
      let ⟨u, reads⟩ ← resolved s x
      let ⟨v, reads'⟩ ← resolved s y
      checkWrite q s dst
      let tail ← follow to (s.set! dst (some (.xor u v)))
      return tail.prepend fun _ _ _ a b => by
        simp [advance, Option.mem_def.mp found, Reference.runOp, imageRead reads a b, imageRead reads' a b,
          imageSet, Word.eval, bind, Except.bind, pure, Except.pure]
    | ⟨.step (.select .lt dst x y yes no) to _, found⟩ =>
      let ⟨u, reads⟩ ← resolved s x
      let ⟨v, reads'⟩ ← resolved s y
      let ⟨t, readsYes⟩ ← resolved s yes
      let ⟨f, readsNo⟩ ← resolved s no
      checkWrite q s dst
      let tail ← follow to (s.set! dst (some (.choose u v t f)))
      return tail.prepend fun _ _ _ a b => by
        by_cases take : Cmp.eval .lt (u.eval a b) (v.eval a b) = true <;>
          simp [advance, Option.mem_def.mp found, Reference.runOp, imageRead reads a b, imageRead reads' a b,
            imageRead readsYes a b, imageRead readsNo a b, take, imageSet, Word.eval,
            bind, Except.bind, pure, Except.pure]
    | ⟨.step (.cmp .lt x y) yes no, found⟩ =>
      let ⟨u, reads⟩ ← resolved s x
      let ⟨v, reads'⟩ ← resolved s y
      let t ← follow yes s
      let f ← follow no s
      let exits := fun a b => if Cmp.eval .lt (u.eval a b) (v.eval a b) then t.exitSlots a b else f.exitSlots a b
      -- Only straight tails can witness a join of this predicate. Equal edge
      -- targets, a nested branch, and a common return alone do not qualify.
      let joined := match t.straightReads, f.straightReads with
        | some ts, some fs => yes != no && ts.any fun (site, w) =>
            fs.any fun (other, v) => site == other && w != v
        | _, _ => false
      return ⟨.choose u v t.expression f.expression, exits, none, joined,
        fun p policy mem a b => by
          by_cases take : Cmp.eval .lt (u.eval a b) (v.eval a b) = true <;>
            simp [exits, exec, advance, Option.mem_def.mp found, Reference.runOp, imageRead reads a b,
              imageRead reads' a b, take, bind, Except.bind, pure, Except.pure, t.run, f.run],
        fun a b => by
          by_cases take : Cmp.eval .lt (u.eval a b) (v.eval a b) = true <;>
            simp [exits, Word.eval, take, t.readOutput, f.readOutput]⟩
    | ⟨ins, _⟩ => throw s!"inline proof does not model {repr ins}"
termination_by fuel

private def inlineInputs (proc : CheckedProc) (aIdx bIdx : Nat) : Slots :=
  ((Array.replicate proc.decl.args.length none).set! aIdx (some Word.a)).set! bIdx (some Word.b)

open Reference.Machine in
private structure InlineCertificate where
  proc : CheckedProc
  out : Nat
  aIdx : Nat
  bIdx : Nat
  yes : UInt64
  no : UInt64
  exitSlots : UInt64 → UInt64 → Reference.Slots
  correct : ∀ p policy mem a b,
    exec p policy 64 (frame proc (image a b (inlineInputs proc aIdx bIdx))) [] mem =
      .ok (.returned true (exitSlots a b), mem) ∧
    Reference.readArg (exitSlots a b) (.reg out) = .ok (if signedWord b < signedWord a then yes else no)

open Reference.Machine in
private def certifyInline (proc : CheckedProc) (out aIdx bIdx : Nat) (yes no : UInt64) (needsJoin : Bool) :
    Result InlineCertificate := do
  if vacant : proc.decl.locals.all (·.byteSource.isNone) = true then
    let count := proc.decl.locals.length
    let inputs := inlineInputs proc aIdx bIdx
    let linked ← projectInline proc out 0 64 [] (inputs ++ Array.replicate count none)
    unless !needsJoin || linked.joined do
      throw "inline branch proof requires a shared read of differing values"
    if h : linked.expression = specification yes no then
      return ⟨proc, out, aIdx, bIdx, yes, no, linked.exitSlots, fun p policy mem a b => by
        have vacant' : Reference.VacantLocals proc count := ⟨rfl, vacant⟩
        have initial : frame proc (image a b inputs) = ⟨proc, 0, image a b (inputs ++ Array.replicate count none)⟩ := by
          simp [frame, Reference.entry_vacant_locals vacant', count, image]
        constructor
        · rw [initial]
          exact linked.run p policy mem a b
        · rw [linked.readOutput, certifiedProjection linked.expression yes no h]⟩
    else throw s!"signed predicate mismatch: inline Reference projection {repr linked.expression}"
  else throw "inline proof requires vacant locals"

#print axioms certifyInline

private def accept (program : Checked) (entry kind mode : String) :
    Result (Certificate × Option InlineCertificate) := do
  let proc ← program.procedure entry
  let out ← wordFrame proc
  let inputs := proc.decl.args.zipIdx.filter (·.1.live)
  let [(_,a),(_,b)] := inputs | throw "expected two ordered word inputs"
  let initial := (Array.replicate proc.decl.slots.length none).set! a (some Word.a) |>.set! b (some Word.b)
  let frame ← project program proc out 0 64 initial
  let expected ← match kind with
    | "value" => pure ((1 : UInt64),(0 : UInt64))
    | "branch" | "join" => pure ((17 : UInt64),(29 : UInt64))
    | _ => throw "expected value, branch or join"
  let (yes,no) := expected
  let [site] := frame.sites | throw "expected one witnessed predicate site"
  unless site.isBranch == (kind != "value") do
    throw "expected the selected value/branch lowering route"
  unless (mode == "inline" && frame.calls == 0) || (mode == "shared" && frame.calls == 1) do
    throw s!"expected {mode} call shape, observed {frame.calls} calls"
  let full ← if mode == "inline" then some <$> certifyInline proc out a b yes no (kind == "join")
             else pure none
  if h : frame.output = specification yes no then
    return (⟨frame.output,yes,no,site,site.referenceStep,certifiedProjection frame.output yes no h⟩, full)
  else throw s!"signed predicate mismatch: {repr frame.output}"

end SignedPredicate

def main (args : List String) : IO UInt32 := do
  let [path,entry,kind,mode] := args | throw (IO.userError "expected path entry value|branch|join inline|shared")
  let program ← Vive.Compiler.load path
  match SignedPredicate.accept program entry kind mode with
  | .ok (_, full) =>
    if full.isSome then IO.println "certified complete inline Reference frame"
    IO.println s!"certified {entry} {mode}"
    return 0
  | .error msg =>
    (← IO.getStderr).putStrLn msg
    return 1
