import Vive.Core.Reference.Machine

namespace Vive.Core.Reference

private def quiet (p : IEEE.Precision) (x : IEEE.Raw p) := match IEEE.decode p x with
  | .nan _ q _ => q | _ => false

/-- A scalar step may choose its quiet NaN payload once at the producing
    instruction. Subsequent instructions see the bits actually stored. -/
inductive ScalarStep (policy : RunPolicy) (s : Slots) (mem : Memory) (dst : Nat)
    (op : ScalarInstr) : Effect → Prop where
  | canonical (executed : runOp policy s mem (.scalar dst op) = .ok e) : ScalarStep policy s mem dst op e
  | nan (arithmetic : ScalarOp.arithmetic op = true)
      (computed : scalarResult s op = .ok (some (.fp p ref)))
      (original : quiet p ref = true) (selected : quiet p choice = true) :
      ScalarStep policy s mem dst op ⟨true, s.set! dst (some (.fp p choice)), mem⟩

/-- Every scalar step preserves memory and all slots except its destination. -/
theorem ScalarStep.frame {policy s mem dst op e} (step : ScalarStep policy s mem dst op e) :
    e.mem = mem ∧ ∀ i, dst ≠ i → e.slots[i]? = s[i]? := by
  cases step with
  | canonical executed =>
    cases computed : scalarResult s op with
    | error err => simp [runOp,computed,bind,Except.bind] at executed
    | ok value =>
      cases value <;> simp [runOp,computed,bind,Except.bind,pure,Except.pure] at executed
      all_goals subst e
      · exact ⟨rfl, fun _ _ => rfl⟩
      · exact ⟨rfl, fun i away => by simp [Array.set!_eq_setIfInBounds,
           Array.getElem?_setIfInBounds_ne away]⟩
  | nan => exact ⟨rfl, fun i away => by simp [Array.set!_eq_setIfInBounds,
             Array.getElem?_setIfInBounds_ne away]⟩

/-- Bit import refusal observes the full word and leaves all slots unchanged. -/
theorem high_bits_refuse {s : Slots} {a : Arg} {w : UInt64}
    (read : readArg s a = .ok w) (high : 2^32 ≤ w.toNat) (policy : RunPolicy) (mem : Memory) (dst : Nat) :
    runOp policy s mem (.scalar dst (.fromBits .binary32 a)) = .ok ⟨false,s,mem⟩ := by
  have bound : ¬ w.toNat < 2^IEEE.Precision.binary32.width := Nat.not_lt.mpr high
  simp [runOp,scalarResult,read,bound,bind,Except.bind,pure,Except.pure]

/-- Checked narrowing accepts exactly the values representable by one octet. -/
theorem octet_of_word {s : Slots} {a : Arg} {w : UInt64} (read : readArg s a = .ok w)
    (policy : RunPolicy) (mem : Memory) (dst : Nat) :
    runOp policy s mem (.scalar dst (.octetOfWord a)) =
      .ok (if w.toNat < 256 then ⟨true, s.set! dst (some (.octet w.toUInt8)), mem⟩
           else ⟨false, s, mem⟩) := by
  by_cases fits : w.toNat < 256 <;> simp [runOp, scalarResult, read, fits, bind, Except.bind, pure, Except.pure]

/-- Widening preserves the value of every initialized octet. -/
theorem word_of_octet {s : Slots} {src : Nat} {b : UInt8} (read : liveAt s src = .ok (.octet b))
    (policy : RunPolicy) (mem : Memory) (dst : Nat) :
    runOp policy s mem (.scalar dst (.wordOfOctet src)) =
      .ok ⟨true, s.set! dst (some (.word b.toUInt64)), mem⟩ := by
  simp [runOp, scalarResult, read, bind, Except.bind, pure, Except.pure]

namespace Machine

/-- Extend the actual control-flow machine with the one locally permitted
    choice. Frame ownership, call restoration and all other steps use advance. -/
inductive Permitted (p : Checked) (policy : RunPolicy) (f : Frame) (stack : List Continuation)
    (mem : Memory) : Next → Prop where
  | ordinary (ran : advance p policy f stack mem = .ok result) : Permitted p policy f stack mem result
  | scalar (atPC : f.proc.code[f.pc]? = some (.step (.scalar dst op) yes no))
      (allowed : ScalarStep policy f.slots mem dst op effect) :
      Permitted p policy f stack mem
        (.next { f with pc := if effect.ok then yes else no, slots := effect.slots } stack effect.mem)

end Machine

/-- Bit transport and sign changes have one outcome. The choice of arithmetic
    NaN payload and the ambient floating-point environment play no role. -/
theorem ScalarStep.bitOnly {policy s mem dst op e} (bits : ScalarOp.arithmetic op = false) :
    ScalarStep policy s mem dst op e ↔ runOp policy s mem (.scalar dst op) = .ok e := by
  constructor
  · intro step
    cases step with
    | canonical ran => exact ran
    | nan arith _ _ _ => simp [bits] at arith
  · exact .canonical

/-- The short-circuit native check admits exactly the original MXCSR masks.
    Execution of the non-waiting x87 branch is tested at the native boundary. -/
theorem x86_admission_masks (mx : BitVec 32) :
    (mx &&& (0x8040 ||| 0x6000) = 0 ∧ mx &&& 0x1f80 = 0x1f80) ↔ mx &&& 0xffc0 = 0x1f80 := by
  let mode : BitVec 32 := 0x8040 ||| 0x6000
  let masks : BitVec 32 := 0x1f80
  change (mx &&& mode = 0 ∧ mx &&& masks = masks) ↔ mx &&& 0xffc0 = masks
  constructor
  · rintro ⟨off, on⟩
    have split : mx &&& (mode ||| masks) = (mx &&& mode) ||| (mx &&& masks) := by
      ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_or]
      cases mx[i] <;> rfl
    rw [show (0xffc0 : BitVec 32) = mode ||| masks by decide, split, off, on]
    decide
  · intro same
    constructor
    · have h := congrArg (fun n : BitVec 32 => n &&& mode) same
      simpa only [BitVec.and_assoc, show (0xffc0 : BitVec 32) &&& mode = mode by decide,
        show masks &&& mode = 0 by decide] using h
    · have h := congrArg (fun n : BitVec 32 => n &&& masks) same
      simpa only [BitVec.and_assoc, show (0xffc0 : BitVec 32) &&& masks = masks by decide,
        BitVec.and_self] using h

end Vive.Core.Reference
