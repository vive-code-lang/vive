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
private def writeSlot (p : CheckedProc) (s : Slots) (i : Nat) (v : Option Word) : Result Slots := do
  unless i < s.size && !(p.decl.args[i]?.any (·.live)) do
    throw s!"unsupported write to slot {i} in {p.decl.name}"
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

private def accept (program : Checked) (entry kind mode : String) : Result Certificate := do
  let proc ← program.procedure entry
  let out ← wordFrame proc
  let inputs := proc.decl.args.zipIdx.filter (·.1.live)
  let [(_,a),(_,b)] := inputs | throw "expected two ordered word inputs"
  let initial := (Array.replicate proc.decl.slots.length none).set! a (some Word.a) |>.set! b (some Word.b)
  let frame ← project program proc out 0 64 initial
  let expected ← match kind with
    | "value" => pure ((1 : UInt64),(0 : UInt64))
    | "branch" => pure ((17 : UInt64),(29 : UInt64))
    | _ => throw "expected value or branch"
  let (yes,no) := expected
  let [site] := frame.sites | throw "expected one witnessed predicate site"
  unless site.isBranch == (kind == "branch") do
    throw "expected the selected value/branch lowering route"
  unless (mode == "inline" && frame.calls == 0) || (mode == "shared" && frame.calls == 1) do
    throw s!"expected {mode} call shape, observed {frame.calls} calls"
  if h : frame.output = specification yes no then
    return ⟨frame.output,yes,no,site,site.referenceStep,certifiedProjection frame.output yes no h⟩
  else throw s!"signed predicate mismatch: {repr frame.output}"

end SignedPredicate

def main (args : List String) : IO UInt32 := do
  let [path,entry,kind,mode] := args | throw (IO.userError "expected path entry value|branch inline|shared")
  let program ← Vive.Compiler.load path
  match SignedPredicate.accept program entry kind mode with
  | .ok _ =>
    IO.println s!"certified {entry} {mode}"
    return 0
  | .error msg =>
    (← IO.getStderr).putStrLn msg
    return 1
