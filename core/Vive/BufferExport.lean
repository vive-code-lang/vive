import Vive.Model.Scheduler

/-! Host admission for a call with one privately owned copy of an array of
words. Both exits return an owner and a word. The returned owner can be a
replacement. Foreign pointer validity and making the copy are host operations. -/
namespace Vive.BufferExport

open Language
open Standard (Ctx Op Cut Local Shared Event)

private def context (result : System.Kind) (scratch : Nat) : Ctx :=
  ((.owner :: result :: List.replicate scratch .vacant, {}), none, none)

def input (scratch : Nat) := context .vacant scratch
def output (scratch : Nat) := context .word scratch

structure Entry (p : Model.Scheduler.Checked) where
  procId : Nat
  decl : Proc Ctx Op Cut
  lookup : p.core[procId]? = some decl
  hostEntry : p.checkHostEntry procId 2 = .ok ()
  scratch : Nat
  accepts : decl.entry = input scratch
  returns : decl.exits = (output scratch, output scratch)

def Entry.slots {p : Model.Scheduler.Checked} (e : Entry p) := e.scratch + 2

def check (p : Model.Scheduler.Checked) (name : String) : Frontend.Result (Entry p) := do
  let i ← Frontend.nameIndex "exported procedure" name p.names
  match host : p.checkHostEntry i 2, lookup : p.core[i]? with
  | .error message, _ => throw message
  | .ok (), none => throw s!"missing exported procedure '{name}'"
  | .ok (), some decl =>
    let scratch := decl.entry.1.1.length - 2
    if accepts : decl.entry = input scratch then
      if returns : decl.exits = (output scratch, output scratch) then
        return ⟨i, decl, lookup, host, scratch, accepts, returns⟩
      else throw s!"buffer export '{name}': both exits must return an owner and a word, with vacant scratch and no capabilities"
    else throw s!"buffer export '{name}': expected an owner, a vacant result, vacant scratch and no capabilities"

private def copied (words : Array System.Word) : System.Row := ⟨0, 1, .owner 0 words, [], []⟩

private def emptyTail (n : Nat) := (List.range n).map fun i => System.Row.empty (i + 1)

def Entry.initial {p : Model.Scheduler.Checked} (e : Entry p) (words : Array System.Word) : Local :=
  ((copied words :: emptyTail (e.scratch + 1), {owned := {}}), none, none)

def Entry.grants {p : Model.Scheduler.Checked} (e : Entry p) : Vive.Runtime.Service.Grants :=
  ⟨e.slots, {}, false, false⟩

private theorem heap_rep {p : Model.Scheduler.Checked} (e : Entry p) (words : Array System.Word) :
    System.Rep (List.range e.slots) (input e.scratch).1.1 (e.initial words).1.1 := by
  constructor
  · simp [System.shape, Entry.initial, copied, emptyTail, input, context, System.Row.empty,
      System.Val.kind, Function.comp_def, List.map_const', List.replicate_succ]
  · simp only [System.banks, Entry.initial, copied, emptyTail, List.map_cons, List.map_map]
    rw [show List.range e.slots = 0 :: (List.range (e.scratch + 1)).map Nat.succ from
      List.range_succ_eq_map]
    exact .refl _
  · exact List.nodup_range
  · intro row member
    rcases List.mem_cons.mp member with eq | tail
    · subst row; exact .refl _
    · obtain ⟨bank, _, rfl⟩ := List.mem_map.mp tail
      exact System.empty_accounted _

private theorem initialBirths {p : Model.Scheduler.Checked} (e : Entry p) (words : Array System.Word) :
    System.born (e.initial words).1.1 = [(0,0)] := by
  have tail : (List.range (e.scratch + 1)).flatMap (fun _ => ([] : List System.Identity)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  simp [Entry.initial, System.born, copied, emptyTail, System.Row.empty, System.Row.acquired,
    List.flatMap_map, Function.comp_def, tail]
  rfl

private theorem represented {p : Model.Scheduler.Checked} (e : Entry p) (words : Array System.Word) :
    (Standard.model 1 Standard.ticket 0).rep e.grants.territory e.decl.entry
      (e.initial words) e.grants.shared := by
  rw [e.accepts]
  refine ⟨⟨heap_rep e words, ⟨rfl, ?_, fun _ _ => rfl, ?_⟩⟩, Frame.Rep.empty, Frame.Rep.empty⟩
  · intro side _; cases side <;> rfl
  · intro _ h; cases h

/-- The wrapper may read slot 1 and release the owner currently in slot 0.
Its identity and contents can differ from the initially copied array. -/
structure Result (x : Local) (issued : List System.Identity) : Prop where
  owner : ∃ row epoch cells, x.1.1[0]? = some row ∧ row.val = .owner epoch cells
  word : ∃ w, System.getWord? x.1.1 1 = some w
  released : ∃ closed, System.exec (.release 0) x.1.1 true = some (true,closed) ∧
    (closed.flatMap System.Row.terminalIds).Perm issued ∧
    (closed.flatMap System.Row.terminalIds).Nodup

private theorem result_of_rep {p : Model.Scheduler.Checked} (e : Entry p)
    (h : (Standard.model 1 Standard.ticket 0).rep e.grants.territory
      (output e.scratch) x g) (births : (System.born x.1.1).Perm issued) : Result x issued := by
  obtain ⟨row, atSlot, kind⟩ := h.1.1.slotAt (i := 0) (k := .owner) rfl
  refine ⟨?_, h.1.1.wordAt (i := 1) rfl, ?_⟩
  · cases val : row.val with
    | vacant | word _ => simp [val, System.Val.kind] at kind
    | owner epoch cells => exact ⟨row, epoch, cells, atSlot, val⟩
  · let stop : System.Ctx := .vacant :: .word :: List.replicate e.scratch .vacant
    have checked : System.checkOp (.release 0) (output e.scratch).1.1 =
        some (some stop, none) := rfl
    obtain ⟨b,y,u,raw,arm,valid⟩ := System.primitive_sound h.1.1 (.release 0) true checked
    cases b with
    | false => cases arm
    | true =>
      obtain rfl := Option.some.inj arm
      obtain ⟨receipts,unique⟩ := System.receipts_on_return valid (by simp [stop])
      have same : (System.born y).Perm (System.born x.1.1) := by
        simpa [System.opBirth] using System.exec_births raw
      exact ⟨y,raw,receipts.trans (same.trans births),unique⟩

/-- After a successful private copy, every finite interleaving of the resolved
image preserves its resource invariants. The initial allocation belongs to the
wrapper; later births come from the actual execution. Unwinding the heap at
any prefix accounts for all of them. On either return the wrapper can read its
result word and release its one remaining owner, settling each birth once. -/
theorem call_safe {p : Model.Scheduler.Checked} (e : Entry p) (words : Array System.Word)
    (turns : List (Turn Event)) :
    let start : Machine Local Cut := .active e.procId 0 (e.initial words)
    let shared := e.grants.shared
    let issued := (0, 0) :: StandardHistory.history 1 Standard.ticket p.image start shared turns
    let model := Standard.model 1 Standard.ticket 0
    ∃ s g, run (Standard.runtime 1 Standard.ticket) p.image start shared turns = some (s,g) ∧
      model.world g ∧ StandardHistory.HeapPrefix s issued ∧ StandardHistory.HeapUnwind s issued ∧
      ∀ b x, s.result? = some (b,x) →
        model.rep e.grants.territory (output e.scratch) x g ∧ Result x issued := by
  have world : (Standard.model 1 Standard.ticket 0).world e.grants.shared := by
    exact ⟨⟨True.intro, by constructor <;> simp [Vive.Runtime.Service.Grants.shared]⟩,
      Publish.empty_valid _, ⟨by change 0 ≤ 1; decide, Or.inl rfl⟩⟩
  obtain ⟨s,g,ran,typed,good,fin⟩ := checked_run (Standard.laws 1 Standard.ticket 0)
    p.admitted e.lookup (represented e words) world turns
  have custody := StandardHistory.typed_custody typed
  have unique := custody.names.nodup_iff.mpr custody.unique
  have actual := StandardHistory.run_births ran
  simp only [StandardHistory.rows, StandardHistory.heapTree, System.allRows,
    initialBirths, List.singleton_append] at actual
  have hp : StandardHistory.HeapPrefix s _ := ⟨(System.global_accounted custody.good).trans actual,
    System.global_nodup custody.good unique, System.forkSafe_of_banks _ unique⟩
  refine ⟨s,g,ran,good,hp,hp.unwind,?_⟩
  intro b x out
  have rep := fin b x out
  change (System.born (StandardHistory.rows s)).Perm _ at actual
  rw [StandardHistory.result_rows out] at actual
  rw [e.returns] at rep
  cases b <;> exact ⟨rep, result_of_rep e rep actual⟩

end Vive.BufferExport
