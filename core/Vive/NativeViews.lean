import Vive.C.Statement
import Vive.SystemViewCheck
import Vive.ViewOrder

/-! System view bodies contain a finite, data-independent tree of accesses.
    Lower its checked leaves in source order. The only input-dependent decision
    is whether the entire view fits in the owner's allocation. -/
namespace Vive.NativeViews

open Vive.Memory Vive.System

private def events (p : Memory.Program) := p.events (rootView (requiredCells p))

/-- Changing the root length changes its admission check, but no address of an
    admitted leaf. Fork child ranges already use offsets in the same allocation. -/
theorem root_events (p : Memory.Program) (a b : Nat) :
    p.events (rootView a) = p.events (rootView b) := by
  induction p with
  | skip | access | fork => rfl
  | seq p q ih jh => simp only [Program.events, ih, jh]

private theorem coordinates (ok : viewStructuralOK p = true) (e : Event)
    (listed : e ∈ events p) : e.addr.1 = 0 ∧ e.addr.2 < requiredCells p := by
  obtain ⟨i, bound, addr, _⟩ := (p.sound _ ok).2 e listed
  rw [← addr]
  exact ⟨rfl, by simpa [rootView, Span.addr] using bound⟩

/-- Interpreted target accesses have a native word and offset, no allocation
    identity or loan at runtime. A view load has no observable result. -/
inductive Access where
  | load (offset : Nat)
  | store (offset : Nat) (value : UInt64)
deriving DecidableEq, Repr

def lowerEvent (e : Event) : Access :=
  match e.action with
  | .load => .load e.addr.2
  | .store value => .store e.addr.2 value.toUInt64

def lower (p : Memory.Program) := (events p).map lowerEvent

abbrev Cells := Nat → UInt64

def project (mem : Store) : Cells := fun i => (mem (0, i)).toUInt64

def Access.step : Access → Cells → Cells
  | .load _, mem => mem
  | .store index value, mem => fun i => if i = index then value else mem i

private theorem lower_step (e : Event) (mem : Store) (base : e.addr.1 = 0) :
    (lowerEvent e).step (project mem) = project (e.perform mem).1 := by
  obtain ⟨⟨base, index⟩, op⟩ := e
  subst base
  cases op with
  | load => rfl
  | store v =>
    funext i
    by_cases same : i = index <;> simp [lowerEvent, Access.step, project, Event.perform, same]

def execute (code : List Access) (mem : Cells) : Cells :=
  code.foldl (fun state op => op.step state) mem

private theorem lower_list (trace : List Event) (mem : Store)
    (inside : ∀ e ∈ trace, e.addr.1 = 0) :
    execute (trace.map lowerEvent) (project mem) =
      project (Memory.applyTrace trace mem) := by
  induction trace generalizing mem with
  | nil => rfl
  | cons e es ih =>
    simp only [execute, List.map_cons, List.foldl_cons, Memory.applyTrace]
    rw [lower_step e mem (inside e (List.mem_cons_self ..))]
    exact ih _ (fun e he => inside e (List.mem_cons_of_mem _ he))

theorem erase_accesses (ok : viewStructuralOK p = true) (mem : Store) :
    execute (lower p) (project mem) =
      project (Memory.applyTrace (events p) mem) :=
  lower_list _ _ (fun e h => (coordinates ok e h).1)

theorem native_offset_fits (ok : viewStructuralOK p = true) (enough : requiredCells p ≤ size)
    (e : Event) (included : e ∈ events p) : e.addr.2 < size :=
  Nat.lt_of_lt_of_le (coordinates ok e included).2 enough

/-- All target offsets fit before emitting any load/store. A literal extent
    exceeding the ABI's word width necessarily takes the source failure edge. -/
def permits (p : Memory.Program) (size : Nat) : Bool :=
  viewStructuralOK p && decide (requiredCells p < 2^64) && decide (requiredCells p ≤ size)

theorem permits_iff (sizeFits : size < 2^64) :
    permits p size = true ↔ p.checkRoot #[size] (rootView size) = true := by
  have fits : (rootView size).span.fits #[size] := by simp [rootView, Span.fits]
  simp only [permits, Bool.and_eq_true, decide_eq_true_eq, Program.checkRoot,
    decide_eq_true fits, Bool.true_and, view_check_iff]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Nat.lt_of_le_of_lt h.2 sizeFits⟩, h.2⟩⟩

/-- Every legal source schedule yields the very same native word at every
    offset as the canonical, erased sequence of accesses. -/
theorem schedules_refine (width : size < 2^64) (guard : permits p size = true)
    (schedule : Trace p (rootView size) trace) (mem : Store) :
    (Memory.run? #[size] mem trace).map project = some (execute (lower p) (project mem)) := by
  have accepted := (permits_iff width).mp guard
  have valid := (view_check_iff p size).mp (Bool.and_eq_true_iff.mp accepted).2
  rw [schedule.run_eq_sourceOrder accepted mem, erase_accesses valid.1]
  rw [root_events p size (requiredCells p)]
  rfl

/-- Observable native row, with an in-place cell update modeled extensionally.
    Failure precedes all accesses; the caller retains its original row. -/
def rowResult (p : Memory.Program) (r : Row) : Option Row :=
  match r.val with
  | .owner epoch old =>
    if permits p old.size then
      let words := execute (lower p) (project (readCells old))
      some {r with val := .owner epoch (Array.ofFn (fun i : Fin old.size => words i.val))}
    else none
  | _ => none

/-- On a live owner whose extent fits the native word width, the row and
    failure edge are exactly those of the hosted System instruction. This
    includes every untouched cell, the bank, receipt history and saved stack. -/
theorem row_refines (owned : r.val = .owner epoch old) (width : old.size < 2^64) (choice : Bool) :
    rowResult p r = runView? p r choice := by
  simp only [rowResult, runView?, owned]
  by_cases h : permits p old.size = true
  · have accepted := (permits_iff width).mp h
    have structural := ((view_check_iff p old.size).mp (Bool.and_eq_true_iff.mp accepted).2).1
    rw [if_pos h, if_pos accepted,
      (viewTrace_valid p (rootView old.size) choice).run_eq_sourceOrder accepted (readCells old),
      erase_accesses structural (readCells old), root_events p old.size (requiredCells p)]
    rfl
  · rw [if_neg h, if_neg (fun accepted => h ((permits_iff width).mpr accepted))]

private def Access.emit (cells : String) : Access → String
  | .load i => s!"(void){cells}[UINT64_C({i})];"
  | .store i v => s!"{cells}[UINT64_C({i})] = UINT64_C({v});"

def emitCells (cells length : String) (yes no : Nat) (body : Memory.Program) : List C.Statement := Id.run do
  let needed := requiredCells body
  if !viewStructuralOK body || needed ≥ 2^64 then return [C.go no]
  let guard := if needed = 0 then [] else [s!"if ({length} < UINT64_C({needed})) " ++ C.go no]
  return guard ++ (lower body).map (C.Statement.text ∘ Access.emit cells) ++ [C.go yes]

def emit (slot yes no : Nat) (body : Memory.Program) :=
  emitCells s!"r[{slot}].v.owner.cells" s!"r[{slot}].v.owner.length" yes no body

end Vive.NativeViews
