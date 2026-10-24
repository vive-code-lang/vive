import Std

namespace Colang.Scan

/-- A frame always starts with a byte. Its remaining fields may bind further bytes,
    or skip a payload whose length was read earlier. Slot zero is the newest byte. -/
inductive Fields : Nat → Type where
  | done : Fields n
  | byte (rest : Fields (n + 1)) : Fields n
  | skip (width : Fin n) (rest : Fields n) : Fields n

abbrev Registers (n : Nat) := Fin n → UInt8

/-- Cursor semantics. Successful skips change an index without reading any payload. -/
def Fields.parse (bytes : Array UInt8) :
    Fields n → Registers n → Nat → Option Nat
  | .done, _, pos => some pos
  | .byte rest, regs, pos =>
    if h : pos < bytes.size then
      rest.parse bytes (Fin.cases bytes[pos] regs) (pos + 1)
    else none
  | .skip width rest, regs, pos =>
    let length := (regs width).toNat
    if length ≤ bytes.size - pos then rest.parse bytes regs (pos + length)
    else none

theorem Fields.parse_bounds (body : Fields n) (bytes : Array UInt8) (regs : Registers n)
    (pos stop : Nat) (bound : pos ≤ bytes.size) (ok : body.parse bytes regs pos = some stop) :
    pos ≤ stop ∧ stop ≤ bytes.size := by
  induction body generalizing pos with
  | done =>
    obtain rfl : pos = stop := Option.some.inj ok
    exact ⟨Nat.le_refl _, bound⟩
  | byte rest ih =>
    simp only [Fields.parse] at ok
    split at ok <;> try contradiction
    obtain ⟨h, h'⟩ := ih _ _ (by omega) ok
    exact ⟨by omega, h'⟩
  | skip ix rest ih =>
    simp only [Fields.parse] at ok
    split at ok <;> try contradiction
    obtain ⟨h, h'⟩ := ih _ _ (by omega) ok
    exact ⟨by omega, h'⟩

inductive Outcome where
  | complete (frames : Nat)
  | truncated (headerOffset : Nat)
deriving Repr, DecidableEq

/-- The iteration check authorizes the first byte load. Even an empty payload
    advances past that byte, so the checked program terminates for every input. -/
def run (body : Fields 1) (bytes : Array UInt8) (pos frames : Nat) : Outcome :=
  if h : pos < bytes.size then
    let regs : Registers 1 := fun _ => bytes[pos]
    match parsed : body.parse bytes regs (pos + 1) with
    | none => .truncated pos
    | some stop => run body bytes stop (frames + 1)
  else .complete frames
termination_by bytes.size - pos
decreasing_by
  obtain ⟨_, _⟩ := body.parse_bounds bytes _ _ _ (by omega) parsed
  omega

def scan (body : Fields 1) (bytes : Array UInt8) : Outcome := run body bytes 0 0

/-- One length byte, then exactly that many uninterpreted bytes. -/
def framedBytes : Fields 1 := .skip 0 .done

/-- Independent grammar for the observable result. A truncation is reachable
    only after a sequence of whole frames, at the very first incomplete header. -/
inductive Framed (bytes : Array UInt8) : Nat → Nat → Outcome → Prop where
  | endOfInput : Framed bytes bytes.size count (.complete count)
  | incomplete (header : pos < bytes.size)
      (short : bytes.size < pos + 1 + bytes[pos].toNat) :
      Framed bytes pos count (.truncated pos)
  | frame (header : pos < bytes.size) (fits : pos + 1 + bytes[pos].toNat ≤ bytes.size)
      (tail : Framed bytes (pos + 1 + bytes[pos].toNat) (count + 1) answer) :
      Framed bytes pos count answer

theorem run_framed (bytes : Array UInt8) (pos count : Nat) (bound : pos ≤ bytes.size) :
    Framed bytes pos count (run framedBytes bytes pos count) := by
  rw [run]
  split
  next h =>
    simp only [framedBytes, Fields.parse]
    by_cases fit : bytes[pos].toNat ≤ bytes.size - (pos + 1)
    · rw [if_pos fit]
      exact .frame h (by omega) (run_framed bytes _ _ (by omega))
    · rw [if_neg fit]
      exact .incomplete h (by omega)
  next h =>
    have he : pos = bytes.size := by omega
    subst pos
    exact .endOfInput
termination_by bytes.size - pos

/-- The grammar also determines the result, including its exact header offset. -/
theorem Framed.result (deriv : Framed bytes pos count answer) :
    run framedBytes bytes pos count = answer := by
  induction deriv with
  | endOfInput => rw [run]; simp
  | incomplete header short =>
    rw [run, dif_pos header]
    simp only [framedBytes, Fields.parse]
    rw [if_neg (by omega)]
  | frame header fits tail ih =>
    rw [run, dif_pos header]
    simp only [framedBytes, Fields.parse]
    rw [if_pos (by omega)]
    exact ih

theorem scan_iff : scan framedBytes bytes = answer ↔ Framed bytes 0 0 answer :=
  ⟨fun h => h ▸ run_framed _ _ _ (Nat.zero_le _), fun h => h.result⟩

/-- Each complete frame consumed at least its header. Every reported error names
    an actual byte of the input. -/
theorem Framed.result_bounds (deriv : Framed bytes pos count answer) (prior : count ≤ pos) :
    match answer with
    | .complete n => n ≤ bytes.size
    | .truncated i => pos ≤ i ∧ i < bytes.size := by
  induction deriv with
  | endOfInput => exact prior
  | incomplete header short => exact ⟨Nat.le_refl _, header⟩
  | frame header fits tail ih =>
    have rest := ih (by omega)
    split at rest <;> simp_all <;> omega

/-- The ABI uses one size_t. Unsigned complement of an offset equals max - offset. -/
def Outcome.encode (max : Nat) : Outcome → Nat
  | .complete frames => frames
  | .truncated start => max - start

def decode (max word : Nat) : Outcome :=
  if word ≤ max / 2 then .complete word else .truncated (max - word)

theorem decode_scan (max : Nat) (bytes : Array UInt8) (limit : bytes.size ≤ max / 2) :
    decode max ((scan framedBytes bytes).encode max) = scan framedBytes bytes := by
  have grammar := run_framed bytes 0 0 (Nat.zero_le _)
  change Framed bytes 0 0 (scan framedBytes bytes) at grammar
  cases h : scan framedBytes bytes <;> rw [h] at grammar <;>
    have bound := grammar.result_bounds (Nat.le_refl _) <;>
    simp only [Outcome.encode, decode] <;> split <;> simp_all <;> omega

#guard scan framedBytes #[] = .complete 0
#guard scan framedBytes #[0, 2, 255, 42, 1, 0] = .complete 3
#guard scan framedBytes #[0, 2, 255] = .truncated 1
#guard scan framedBytes #[255] = .truncated 0

-- Another legal format reads two headers before consuming either payload.
private def pairOfPayloads : Fields 1 := .byte (.skip 1 (.skip 0 .done))
#guard scan pairOfPayloads #[2, 1, 10, 11, 12] = .complete 1
#guard scan pairOfPayloads #[2, 1, 10, 11] = .truncated 0

/-- Erasing a field program replaces bounded slot references with integer registers. -/
inductive Op where
  | bindByte (dst : Nat)
  | skip (src : Nat)
deriving Repr

def Fields.lower (fresh : Nat) (location : Fin n → Nat) : Fields n → List Op
  | .done => []
  | .byte rest => .bindByte fresh :: rest.lower (fresh + 1) (Fin.cases fresh location)
  | .skip i rest => .skip (location i) :: rest.lower fresh location

/-- Native code keeps a moving pointer and the remaining length. The pointer
    offset and remaining bytes always partition the original slice. -/
structure Cursor (size : Nat) where
  pos : Nat
  remaining : Nat
  covers : pos + remaining = size
deriving DecidableEq

def Cursor.take (cur : Cursor size) (n : Nat) (fits : n ≤ cur.remaining) : Cursor size :=
  ⟨cur.pos + n, cur.remaining - n, by have := cur.covers; omega⟩

theorem Cursor.live (cur : Cursor size) : 0 < cur.remaining ↔ cur.pos < size := by
  have := cur.covers
  omega

theorem Cursor.offset (cur : Cursor size) : size - cur.remaining = cur.pos := by
  have := cur.covers
  omega

theorem Cursor.fits (cur : Cursor size) (n : Nat) :
    n ≤ cur.remaining ↔ n ≤ size - cur.pos := by have := cur.covers; omega

inductive Exit (α : Type) where
  | advance (stop : α)
  | short
  | unbound (reg : Nat)
deriving DecidableEq

def Exit.ofOption : Option Nat → Exit Nat
  | some pos => .advance pos
  | none => .short

def Exit.position : Exit (Cursor size) → Exit Nat
  | .advance cur => .advance cur.pos
  | .short => .short
  | .unbound slot => .unbound slot

abbrev RegFile := Nat → Option UInt8

/-- The erased machine distinguishes a truncated input from a program that reads
    an uninitialized register. It performs every advance on the actual cursor pair. -/
def exec (bytes : Array UInt8) : List Op → RegFile → Cursor bytes.size → Exit (Cursor bytes.size)
  | [], _, cur => .advance cur
  | .bindByte dst :: ops, regs, cur =>
    if h : 0 < cur.remaining then
      let b := bytes[cur.pos]'(cur.live.mp h)
      exec bytes ops (fun r => if r = dst then some b else regs r) (cur.take 1 h)
    else .short
  | .skip src :: ops, regs, cur =>
    match regs src with
    | none => .unbound src
    | some b =>
      if h : b.toNat ≤ cur.remaining then exec bytes ops regs (cur.take b.toNat h)
      else .short

theorem Fields.lower_refines (body : Fields n) (bytes : Array UInt8) (regs : Registers n)
    (cur : Cursor bytes.size) (fresh : Nat) (loc : Fin n → Nat) (machine : RegFile)
    (below : ∀ i, loc i < fresh) (agree : ∀ i, machine (loc i) = some (regs i)) :
    (exec bytes (body.lower fresh loc) machine cur).position =
      Exit.ofOption (body.parse bytes regs cur.pos) := by
  induction body generalizing cur fresh machine with
  | done => rfl
  | skip i rest ih =>
    simp only [Fields.lower, Fields.parse, exec, agree]
    by_cases h : (regs i).toNat ≤ cur.remaining
    · rw [dif_pos h, if_pos ((cur.fits _).mp h)]
      exact ih _ _ _ _ _ below agree
    · rw [dif_neg h, if_neg (fun fit => h ((cur.fits _).mpr fit))]
      rfl
  | byte rest ih =>
    simp only [Fields.lower, Fields.parse, exec]
    by_cases h : 0 < cur.remaining
    · rw [dif_pos h, dif_pos (cur.live.mp h)]
      apply ih _ (cur.take 1 h)
      · intro i
        refine Fin.cases (Nat.lt_succ_self _) (fun j => ?_) i
        exact Nat.lt_trans (below j) (Nat.lt_succ_self _)
      · intro i
        refine Fin.cases (by simp) (fun j => ?_) i
        simpa [Nat.ne_of_lt (below j)] using agree j
    · rw [dif_neg h, dif_neg (fun live => h (cur.live.mpr live))]
      rfl

def frameOps (body : Fields 1) : List Op := body.lower 1 (fun _ => 0)

def headerRegs (b : UInt8) : RegFile := fun r => if r = 0 then some b else none

/-- At a live header, executing its erased field code advances to exactly the
    parsed offset or reports the same truncation. -/
theorem exec_frame (body : Fields 1) (bytes : Array UInt8) (cur : Cursor bytes.size)
    (live : 0 < cur.remaining) :
    let b := bytes[cur.pos]'(cur.live.mp live)
    (exec bytes (frameOps body) (headerRegs b) (cur.take 1 live)).position =
      Exit.ofOption (body.parse bytes (fun _ => b) (cur.pos + 1)) :=
  body.lower_refines bytes _ (cur.take 1 live) 1 (fun _ => 0) _ (fun _ => Nat.zero_lt_one)
    (by simp [headerRegs])

#guard exec #[4] [.skip 0] (fun _ => none) ⟨0, 1, rfl⟩ = .unbound 0

inductive MachineResult where
  | returned (answer : Outcome)
  | unbound (slot : Nat)
  | timeout
deriving DecidableEq

/-- Fuel bounds the executable model of the target loop. It is absent from C. -/
def machineLoop (bytes : Array UInt8) (ops : List Op) (fuel : Nat)
    (cur : Cursor bytes.size) (count : Nat) : MachineResult :=
  if h : 0 < cur.remaining then
    match fuel with
    | 0 => .timeout
    | fuel + 1 =>
      let header := bytes[cur.pos]'(cur.live.mp h)
      match exec bytes ops (headerRegs header) (cur.take 1 h) with
      | .short => .returned (.truncated (bytes.size - cur.remaining))
      | .unbound slot => .unbound slot
      | .advance stop => machineLoop bytes ops fuel stop (count + 1)
  else .returned (.complete count)

theorem machine_refines (body : Fields 1) (bytes : Array UInt8) (fuel : Nat)
    (cur : Cursor bytes.size) (count : Nat) (enough : cur.remaining ≤ fuel) :
    machineLoop bytes (frameOps body) fuel cur count =
      .returned (run body bytes cur.pos count) := by
  induction fuel generalizing cur count with
  | zero =>
    have done : ¬ 0 < cur.remaining := by omega
    rw [machineLoop, dif_neg done, run, dif_neg (fun live => done (cur.live.mpr live))]
  | succ fuel ih =>
    rw [machineLoop, run]
    by_cases h : 0 < cur.remaining
    · rw [dif_pos h, dif_pos (cur.live.mp h)]
      let header := bytes[cur.pos]'(cur.live.mp h)
      have step : (exec bytes (frameOps body) (headerRegs header) (cur.take 1 h)).position =
          Exit.ofOption (body.parse bytes (fun _ => header) (cur.pos + 1)) := exec_frame body bytes cur h
      dsimp only
      cases e : exec bytes (frameOps body) (headerRegs header) (cur.take 1 h) with
      | short =>
        rw [e] at step
        cases p : body.parse bytes (fun _ => header) (cur.pos + 1) with
        | none => simp only [p, cur.offset]
        | some stop =>
          change Exit.short = Exit.ofOption (body.parse bytes _ (cur.pos + 1)) at step
          simp [p, Exit.ofOption] at step
      | unbound slot =>
        rw [e] at step
        change Exit.unbound slot = Exit.ofOption (body.parse bytes _ (cur.pos + 1)) at step
        cases p : body.parse bytes (fun _ => header) (cur.pos + 1) <;>
          simp [p, Exit.ofOption] at step
      | advance stop =>
        rw [e] at step
        change Exit.advance stop.pos = Exit.ofOption (body.parse bytes _ (cur.pos + 1)) at step
        cases p : body.parse bytes (fun _ => header) (cur.pos + 1) with
        | none => simp [p, Exit.ofOption] at step
        | some j =>
          obtain rfl : stop.pos = j := by simpa [p, Exit.ofOption] using step
          have ordered := body.parse_bounds bytes _ _ _ (by have := cur.live.mp h; omega) p
          have old := cur.covers
          have new := stop.covers
          exact ih stop _ (by omega)
    · rw [dif_neg h, dif_neg (fun live => h (cur.live.mpr live))]

def emitOps : List Op → String → String
  | [], _ => ""
  | .bindByte dst :: rest, onShort =>
    s!"    if (remaining == 0) {onShort}\n" ++
    s!"    const uint8_t b{dst} = *cursor++;\n" ++
    "    --remaining;\n" ++ emitOps rest onShort
  | .skip src :: rest, onShort =>
    s!"    if (b{src} > remaining) {onShort}\n" ++
    s!"    cursor += b{src};\n    remaining -= b{src};\n" ++ emitOps rest onShort

/-- The target uses an immutable C byte array of the supplied length. The pointer
    may be null on empty input. The caller supplies a live array and a length at
    most SIZE_MAX / 2. C rendering and the native compiler are the trust boundary. -/
def emit (name : String) (body : Fields 1) : String :=
  "#include <stddef.h>\n#include <stdint.h>\n\n" ++
  "size_t " ++ name ++ "(const uint8_t *data, size_t length) {\n" ++
  "  const uint8_t *cursor = data;\n" ++
  "  size_t remaining = length, count = 0;\n" ++
  "  while (remaining != 0) {\n" ++
  "    const size_t start = length - remaining;\n" ++
  "    const uint8_t b0 = *cursor++;\n" ++
  "    --remaining;\n" ++
  emitOps (frameOps body) "return ~start;" ++
  "    ++count;\n  }\n  return count;\n}\n"

def translationUnit : String := emit "colang_scan" framedBytes

end Colang.Scan
