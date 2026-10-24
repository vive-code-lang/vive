import Colang.Scan
import Colang.IndexGrants

namespace Colang.Pipeline

open Colang.Scan

inductive Status where
  | complete | malformed | full
  deriving DecidableEq, Repr

structure Report where
  status : Status
  stop : Nat
  headers : List Nat
  deriving DecidableEq, Repr

/-- Source judgment for the indexer. Each successful frame contributes exactly
    its header. A malformed frame wins over exhaustion at that same header. -/
inductive Index (body : Fields 1) (bytes : Array UInt8) : Nat → Nat → Report → Prop where
  | eof : Index body bytes bytes.size room ⟨.complete, bytes.size, []⟩
  | short (live : pos < bytes.size)
      (bad : body.parse bytes (fun _ => bytes[pos]) (pos + 1) = none) :
    Index body bytes pos room ⟨.malformed, pos, []⟩
  | full (live : pos < bytes.size)
      (valid : body.parse bytes (fun _ => bytes[pos]) (pos + 1) = some next) :
    Index body bytes pos 0 ⟨.full, pos, []⟩
  | push (live : pos < bytes.size)
      (valid : body.parse bytes (fun _ => bytes[pos]) (pos + 1) = some next)
      (tail : Index body bytes next room t) :
    Index body bytes pos (room + 1) { t with headers := pos :: t.headers }

abbrev Words := Nat → Nat

def store (memory : Words) (index value : Nat) : Words :=
  fun i => if i = index then value else memory i

def place (memory : Words) (base : Nat) : List Nat → Words
  | [] => memory
  | header :: rest => place (store memory base header) (base + 1) rest

theorem place_frame (memory : Words) (base : Nat) (values : List Nat)
    (outside : i < base ∨ base + values.length ≤ i) : place memory base values i = memory i := by
  induction values generalizing base memory with
  | nil => rfl
  | cons value rest ih =>
    simp only [List.length_cons] at outside
    rw [place, ih (store memory base value) (base + 1) (by omega)]
    simp [store, show i ≠ base by omega]

theorem place_prefix (memory : Words) (base : Nat) (values : List Nat) (i : Nat)
    (valid : i < values.length) : place memory base values (base + i) = values[i] := by
  induction values generalizing memory base i with
  | nil => simp at valid
  | cons value tail ih =>
    cases i with
    | zero =>
      simp only [place, Nat.add_zero, List.getElem_cons_zero]
      rw [place_frame _ _ _ (Or.inl (Nat.lt_succ_self base))]
      simp [store]
    | succ i =>
      simp only [place, List.getElem_cons_succ]
      rw [show base + (i + 1) = base + 1 + i by omega]
      exact ih _ _ i (by simpa using valid)

theorem Index.bounds (index : Index body bytes pos room report) :
    report.headers.length ≤ room ∧ pos ≤ report.stop ∧ report.stop ≤ bytes.size := by
  induction index with
  | eof => simp
  | short h _ | full h _ => simp [Nat.le_of_lt h]
  | push live parsed _ ih =>
    have progress := body.parse_bounds bytes _ _ _ (Nat.succ_le_of_lt live) parsed
    simp only [List.length_cons]
    omega

theorem Index.header_bounds (index : Index body bytes pos room report) (h : indexPos ∈ report.headers) :
    pos ≤ indexPos ∧ indexPos < report.stop := by
  induction index with
  | eof | short | full => simp at h
  | push live parsed tail ih =>
    have advance := body.parse_bounds bytes _ _ _ (Nat.succ_le_of_lt live) parsed
    have stop := tail.bounds
    dsimp only
    rcases List.mem_cons.mp h with rfl | member
    · omega
    · have := ih member
      omega

theorem Index.deterministic (a : Index body bytes pos room x) (b : Index body bytes pos room y) :
    x = y := by
  induction a generalizing y with
  | eof => cases b <;> simp_all <;> omega
  | short => cases b <;> simp_all <;> omega
  | full => cases b <;> simp_all <;> omega
  | push live parsed tail ih =>
    cases b with
    | eof => omega
    | short _ short => simp_all
    | push _ parsed' tail' =>
      have same := Option.some.inj (parsed.symm.trans parsed')
      subst_vars
      rw [ih tail']

structure Reply where
  status : Status
  offset : Nat
  written : Nat
  words : Words

inductive Exit where
  | returned (r : Reply)
  | unbound (slot : Nat)
  | timeout

/-- The index loop IR reuses the erased scanner instruction list. Its output
    words belong to the caller and retain their values outside the prefix. -/
structure Loop where
  fields : List Op

def lower (body : Fields 1) : Loop := ⟨frameOps body⟩

def Loop.run (loop : Loop) (bytes : Array UInt8) (capacity : Nat) (fuel : Nat)
    (cur : Cursor bytes.size) (written : Nat) (mem : Words) : Exit :=
  if h : 0 < cur.remaining then
    match fuel with
    | 0 => .timeout
    | fuel + 1 =>
      let header := bytes[cur.pos]'(cur.live.mp h)
      let start := bytes.size - cur.remaining
      match exec bytes loop.fields (headerRegs header) (cur.take 1 h) with
      | .short => .returned ⟨.malformed, start, written, mem⟩
      | .unbound reg => .unbound reg
      | .advance next =>
        if written = capacity then .returned ⟨.full, start, written, mem⟩
        else loop.run bytes capacity fuel next (written + 1) (store mem written start)
  else .returned ⟨.complete, bytes.size, written, mem⟩

/-- Every typed field program returns exactly the source index and observable
    prefix on all three exits. Its register references are initialized and the
    decreasing cursor bounds the fuel it needs. -/
theorem loop_refines (body : Fields 1) (bytes : Array UInt8) (capacity fuel : Nat)
    (cur : Cursor bytes.size) (written : Nat) (mem : Words)
    (room : written ≤ capacity) (enough : cur.remaining ≤ fuel) :
    ∃ t, Index body bytes cur.pos (capacity - written) t ∧
      (lower body).run bytes capacity fuel cur written mem =
        .returned ⟨t.status, t.stop, written + t.headers.length, place mem written t.headers⟩ := by
  by_cases live : 0 < cur.remaining
  · cases fuel with
    | zero => omega
    | succ fuel =>
      let header := bytes[cur.pos]'(cur.live.mp live)
      have step : (exec bytes (frameOps body) (headerRegs header) (cur.take 1 live)).position =
          Scan.Exit.ofOption (body.parse bytes (fun _ => header) (cur.pos + 1)) :=
        exec_frame body bytes cur live
      cases hp : body.parse bytes (fun _ => header) (cur.pos + 1) with
      | none =>
        have short : exec bytes (frameOps body) (headerRegs header) (cur.take 1 live) = .short := by
          cases e : exec bytes (frameOps body) (headerRegs header) (cur.take 1 live) <;>
            simp_all [Scan.Exit.position, Scan.Exit.ofOption]
        refine ⟨_, .short (cur.live.mp live) hp, ?_⟩
        dsimp only [header] at short
        rw [Loop.run, dif_pos live]
        simp [lower, short, cur.offset, place]
      | some stop =>
        obtain ⟨next, advanced, hpos⟩ : ∃ next,
            exec bytes (frameOps body) (headerRegs header) (cur.take 1 live) = .advance next ∧
            next.pos = stop := by
          cases e : exec bytes (frameOps body) (headerRegs header) (cur.take 1 live) <;>
            simp_all [Scan.Exit.position, Scan.Exit.ofOption]
        by_cases exhausted : written = capacity
        · have noRoom : capacity - written = 0 := by omega
          refine ⟨_, noRoom ▸ Index.full (cur.live.mp live) hp, ?_⟩
          dsimp only [header] at advanced
          rw [Loop.run, dif_pos live]
          simp [lower, advanced, exhausted, cur.offset, place]
        · have progress := body.parse_bounds bytes _ _ _ (cur.live.mp live) hp
          have remaining := cur.covers
          have remaining' := next.covers
          obtain ⟨answer, spec, machine⟩ := loop_refines body bytes capacity fuel next
            (written + 1) (store mem written cur.pos) (by omega) (by omega)
          rw [hpos] at spec
          let t := { answer with headers := cur.pos :: answer.headers }
          refine ⟨t, ?_, ?_⟩
          · rw [show capacity - written = (capacity - (written + 1)) + 1 by omega]
            exact .push (cur.live.mp live) hp spec
          · dsimp only [header] at advanced
            rw [Loop.run, dif_pos live]
            dsimp only [lower]
            simp only [advanced, if_neg exhausted, cur.offset]
            simpa only [lower, t, place, List.length_cons, Nat.add_comm, Nat.add_assoc,
              Nat.add_left_comm] using machine
  · have endPos : cur.pos = bytes.size := by have := cur.covers; omega
    refine ⟨_, endPos ▸ Index.eof, ?_⟩
    rw [Loop.run, dif_neg live]
    simp [endPos, place]
termination_by fuel

def runJob (loop : Loop) (bytes : Array UInt8) (cap : Nat) (mem : Words) : Exit :=
  loop.run bytes cap bytes.size ⟨0, bytes.size, Nat.zero_add _⟩ 0 mem

theorem job_refines (body : Fields 1) (bytes : Array UInt8) (cap : Nat) (mem : Words) :
    ∃ t, Index body bytes 0 cap t ∧ runJob (lower body) bytes cap mem =
      .returned ⟨t.status, t.stop, t.headers.length, place mem 0 t.headers⟩ := by
  simpa [runJob] using loop_refines body bytes cap bytes.size
    ⟨0, bytes.size, Nat.zero_add _⟩ 0 mem (Nat.zero_le _) (Nat.le_refl _)

/-- The LP64 adapter supplies the actual input bytes. The conclusion covers its
    input, all bytes of the committed offsets and both metadata words. -/
structure AccessSafe (sizes : Memory.Layout) (issued : List Memory.Loan) (a : IndexGrants.Args)
    (bytes : Array UInt8) (t : Report) : Prop where
  input : ∀ i : Fin bytes.size, IndexGrants.ByteSafe sizes issued a .input i.val 0
  output : ∀ i < t.headers.length, ∀ b < 8, ∀ v,
    IndexGrants.ByteSafe sizes issued a .output (8*i+b) v
  metadata : ∀ p, p = .written ∨ p = .offset → ∀ b < 8, ∀ v,
    IndexGrants.ByteSafe sizes issued a p b v
  representable : t.stop < 2^64 ∧ t.headers.length < 2^64 ∧ ∀ p ∈ t.headers, p < 2^64

theorem job_safe {args : IndexGrants.Args} (accepted : IndexGrants.check sizes issued args = true)
    (body : Fields 1) (bytes : Array UInt8) (backed : bytes.size = args.len) (mem : Words) :
    ∃ t, Index body bytes 0 args.cap t ∧ runJob (lower body) bytes args.cap mem =
      .returned ⟨t.status, t.stop, t.headers.length, place mem 0 t.headers⟩ ∧
      AccessSafe sizes issued args bytes t := by
  obtain ⟨t, spec, actual⟩ := job_refines body bytes args.cap mem
  refine ⟨t, spec, actual, ?_, ?_, ?_, ?_⟩
  · exact fun i => IndexGrants.input_noFault accepted (backed ▸ i.isLt)
  · exact fun _ hi _ hb v =>
      IndexGrants.output_noFault accepted (Nat.lt_of_lt_of_le hi spec.bounds.1) hb v
  · exact fun _ p _ hb v => IndexGrants.metadata_noFault accepted p hb v
  · have len : args.len < 2^64 := IndexGrants.extent_fits accepted .input
    have cap : 8 * args.cap < 2^64 := IndexGrants.extent_fits accepted .output
    have bound := spec.bounds
    refine ⟨by omega, by omega, fun p hp => ?_⟩
    have inPrefix := spec.header_bounds hp
    omega

private def observe (bytes : Array UInt8) (capacity : Nat) :
    Option (Status × Nat × Nat × List Nat) :=
  match runJob (lower framedBytes) bytes capacity (fun _ => 99) with
  | .returned r => some (r.status, r.offset, r.written, (List.range (capacity + 1)).map r.words)
  | _ => none

-- One packet exposes both exits. At offset 3 the length byte requires two
-- payload bytes and only one remains. The sentinel just past each prefix survives.
example : observe #[0, 1, 99, 2, 99] 2 = some (.malformed, 3, 2, [0, 1, 99]) := by decide
example : observe #[0, 1, 99, 2, 99] 1 = some (.full, 1, 1, [0, 99]) := by decide
example : observe #[] 0 = some (.complete, 0, 0, [99]) := by decide
example : observe #[1] 0 = some (.malformed, 0, 0, [99]) := by decide

/-- C11 rendering of the same loop and field instructions as Loop.run.
    Metadata outputs must be valid, writable size_t values. Inputs can be null
    for an empty byte slice or an empty output slice. -/
def Loop.emit (loop : Loop) : String :=
  "#include <stddef.h>\n#include <stdint.h>\n\n" ++
  "uint32_t colang_index(const uint8_t *restrict src, size_t n,\n" ++
  "    size_t *restrict offsets, size_t capacity, size_t *restrict written, size_t *restrict offset) {\n" ++
  "  const uint8_t *cursor = src;\n" ++
  "  size_t remaining = n, count = 0, stop = n;\n  uint32_t status = 0;\n" ++
  "  while (remaining != 0) {\n" ++
  "    const size_t start = n - remaining;\n    const uint8_t b0 = *cursor++;\n    --remaining;\n" ++
  emitOps loop.fields "{ status = 1; stop = start; break; }" ++
  "    if (count == capacity) { status = 2; stop = start; break; }\n" ++
  "    offsets[count++] = start;\n  }\n" ++
  "  *written = count;\n  *offset = stop;\n  return status;\n}\n"

def translationUnit : String := (lower framedBytes).emit

end Colang.Pipeline
