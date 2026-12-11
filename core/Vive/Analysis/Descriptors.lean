import Vive.System.History
import Vive.Analysis.Bounds

namespace Vive.Analysis.Descriptors

open Language System

private abbrev Statement := Instr Standard.Op Standard.Cut
private abbrev Procedure := Proc Standard.Ctx Standard.Op Standard.Cut

/-- Stores can change a backing cell without changing its allocation. Row
    replacements and even same-length grows are barriers for the native pointer. -/
private def stableOp (slot : Nat) (op : Op) : Bool :=
  match Bounds.writeSlot? op with
  | some dst => slot != dst
  | none => match op with
    | .test .. | .store .. => true
    | .move src dst => slot != src && slot != dst
    | _ => false

def stable (slot : Nat) : Statement → Bool
  | .prim (.inl (.system op)) .. => stableOp slot op
  | .call cut .. => cut.1.1 ≤ slot
  | .jump .. | .branch .. | .ret .. | .tail .. => true
  | _ => false

private def accesses (slot : Nat) : Statement → Bool
  | .prim (.inl (.system (.load _ src _))) .. => slot == src
  | .prim (.inl (.system (.store dst ..))) .. => slot == dst
  | _ => false

/-- Cache only descriptors of owners already live at entry. Stores can make
    C reload a row's length and pointer even when they only write heap cells. -/
def analyze (f : Procedure) : List Nat :=
  if f.blocks.any (fun b => match b.2 with
    | .prim (.inl (.system (.store ..))) .. => true | _ => false) then
    (List.range f.entry.1.1.length).filter fun s =>
      f.entry.1.1[s]? == some .owner &&
      f.blocks.any (accesses s ·.2) && f.blocks.all (stable s ·.2)
  else []

def declarations (slots : List Nat) : List String := slots.flatMap fun i =>
  [s!"uint64_t *const cells_{i} = r[{i}].v.owner.cells;",
   s!"const uint64_t length_{i} = r[{i}].v.owner.length;"]

def cells (slots : List Nat) (i : Nat) : String :=
  if slots.contains i then s!"cells_{i}" else s!"r[{i}].v.owner.cells"

def length (slots : List Nat) (i : Nat) : String :=
  if slots.contains i then s!"length_{i}" else s!"r[{i}].v.owner.length"

/-- Symbolic allocation identity (issuer and epoch), together with its extent.
    The C renderer retains the pointer even for an empty owner and indexes it
    only after a successful bounds check. -/
def descriptor (x : State) (s : Nat) : Option (Identity × Nat) := do
  let row ← x[s]?
  let .owner epoch words := row.val | none
  return ((row.bank, epoch), words.size)

/-- Every snapshot reads an owner from the *current activation's entry*.
    In particular a later successful allocation cannot justify this read. -/
theorem selected_live (selected : s ∈ analyze f) (rep : Rep territory f.entry.1.1 x) :
    ∃ value, descriptor x s = some value := by
  unfold analyze at selected
  split at selected
  · have checks := (List.mem_filter.mp selected).2
    have owned := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).1
    obtain ⟨r, found, kind⟩ := rep.slotAt (beq_iff_eq.mp owned)
    cases val : r.val <;> simp_all [descriptor, Val.kind]
  · contradiction

private theorem store_preserves {s : Nat} (step : exec (.store dst idx v) x env = some (ok, y)) :
    descriptor y s = descriptor x s := by
  simp only [exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some] at step
  obtain ⟨i, _, w, _, r, hr, result⟩ := step
  split at result
  · contradiction
  · cases writing : r.write? i.toNat w with
    | none =>
      simp only [writing, Option.some.injEq, Prod.mk.injEq] at result
      exact result.2 ▸ rfl
    | some fresh =>
      simp only [writing, Option.some.injEq, Prod.mk.injEq] at result
      rw [← result.2]
      by_cases same : dst = s
      · subst dst
        cases value : r.val <;> simp [Row.write?, value] at writing
        obtain ⟨_, rfl⟩ := writing
        have bound := (List.getElem?_eq_some_iff.mp hr).1
        simp [descriptor, List.getElem?_set_self bound, hr, value]
      · simp [descriptor, List.getElem?_set_ne same]

private theorem stableOp_sound (accepted : stableOp s op = true)
    (step : exec op x env = some (ok, y)) : descriptor y s = descriptor x s := by
  unfold stableOp at accepted
  cases dst : Bounds.writeSlot? op with
  | some d =>
    have different : s ≠ d := by simpa [dst] using accepted
    simp [descriptor, (Bounds.write_slot_effect dst step).1 s different]
  | none =>
    simp only [dst] at accepted
    cases op <;> try cases accepted
    case test.refl =>
      simp only [exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
        Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨_, _, _, _, _, rfl⟩ := step
      rfl
    case store.refl => exact store_preserves step
    case move src dest =>
      have apart : s ≠ src ∧ s ≠ dest := by simpa using accepted
      simp only [exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
        Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨_, _, _, _, _, rfl⟩ := step
      simp [descriptor, List.getElem?_set_ne apart.1.symm, List.getElem?_set_ne apart.2.symm]

/-- A call replaces the callee's prefix and rejoins the caller's original
    suffix. Self-tail edges restart at block zero with the current rows. -/
inductive Next : Statement → State → State → Prop where
  | system (step : exec op x env = some (ok, y)) : Next (.prim (.inl (.system op)) yes no) x y
  | call (width : before.length = cut.1.1) (returned : after.length = cut.1.1) :
    Next (.call cut target yes no) (before ++ held) (after ++ held)
  | jump : Next (.jump target) x x
  | branch : Next (.branch yes no) x x
  | selfTail : Next (.tail target) x x
  | fork : Next (.fork cut left right yes no) x y
  | library (notSystem : ∀ op, linked ≠ .inl (.system op)) : Next (.prim linked yes no) x y

theorem stable_next (ok : stable s stmt = true) (step : Next stmt x y) : descriptor y s = descriptor x s := by
  cases step with
  | system actual => exact stableOp_sound ok actual
  | call width returned =>
    have kept : _ ≤ s := of_decide_eq_true ok
    simp [descriptor, List.getElem?_append_right (width ▸ kept),
      List.getElem?_append_right (returned ▸ kept), width, returned]
  | jump | branch | selfTail => rfl
  | fork => cases ok
  | @library linked _ _ _ _ notSystem =>
    cases linked with
    | inr => cases ok
    | inl primitive =>
      cases primitive <;> first | cases ok | exact False.elim (notSystem _ rfl)

theorem selected_stable (selected : s ∈ analyze f) (atBlock : (ctx, stmt) ∈ f.blocks)
    (step : Next stmt x y) : descriptor y s = descriptor x s := by
  unfold analyze at selected
  split at selected
  · have checks := (List.mem_filter.mp selected).2
    exact stable_next (List.all_eq_true.mp (Bool.and_eq_true_iff.mp checks).2 _ atBlock) step
  · contradiction

/-- Any finite path through the procedure preserves its entry descriptor,
    independently of which native branch is taken or how often a loop repeats. -/
theorem descriptor_on_visit (selected : s ∈ analyze f)
    (visit : Visit (fun pc x _ y => ∃ ctx stmt,
      f.blocks[pc]? = some (ctx, stmt) ∧ Next stmt x y) entry pc x) :
    descriptor x s = descriptor entry s := by
  induction visit with
  | entry => rfl
  | next _ taken ih =>
    obtain ⟨_, _, atPC, effect⟩ := taken
    exact (selected_stable selected (List.mem_of_getElem? atPC) effect).trans ih

end Vive.Analysis.Descriptors
