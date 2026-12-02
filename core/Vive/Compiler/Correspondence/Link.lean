-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Equality
import Vive.Core.Reference.Machine

/-! Certify a change in procedure names and definition order on the reachable
    Reference graph. The same proof works across recursion and shared callees. -/
namespace Vive.Compiler.Correspondence.Link
open Core Reference Reference.Machine

abbrev Renaming := String → String

def instruction (rename : Renaming) : Instr → Instr
  | .step (.call n ts args windows) yes no => .step (.call (rename n) ts args windows) yes no
  | other => other

def target : Instr → Option String
  | .step (.call n ..) .. => some n
  | _ => none

/-- Source parameter spellings and line numbers can change. A loan still
    names the same argument positions, in the same order. -/
structure Place where
  ty : Ty
  entry : Bool
  success : Bool
  refusal : Bool
  byValue : Bool
  origin : Option (LoanOrigin Nat)
  brand : Option IR.FieldIdentity
  home : Option (Nat × Nat)
  deriving DecidableEq

def places (d : Proc) : List Place :=
  let index := (d.slots.map (·.name)).idxOf
  d.slots.map fun s => ⟨s.ty,s.live,d.liveOnExit true s,d.liveOnExit false s,
    d.valueInputs.contains s.name,s.origins.map (·.map index),s.brand,s.placeHome⟩

abbrev SameFrame (a b : Proc) : Prop :=
  a.args.length = b.args.length ∧ places a = places b ∧
  a.requiredReadOnly = b.requiredReadOnly ∧ a.capabilities = b.capabilities ∧
  a.locals.toArray.map Slot.byteSource = b.locals.toArray.map Slot.byteSource

theorem entrySlots_eq (h : SameFrame a.decl b.decl) (args : Slots) :
    entrySlots a args = entrySlots b args := by
  let init := fun (source : Option ByteSource) => (source.bind (initialView args)).map Value.byteView
  have same := congrArg (fun src : Array (Option ByteSource) => args ++ src.map init) h.2.2.2.2
  simp only [Array.map_map] at same
  exact same

abbrev Agrees (rename : Renaming) (names : List String) (a b : CheckedProc) : Prop :=
  b.decl.name = rename a.decl.name ∧
  a.decl.nativeLeaf.isNone = true ∧ b.decl.nativeLeaf.isNone = true ∧
  SameFrame a.decl b.decl ∧
  b.code = a.code.map (instruction rename) ∧
  ∀ n ∈ a.code.toList.filterMap target, n ∈ names

def entry (p q : Checked) (rename : Renaming) (names : List String) (n : String) : Prop :=
  match p.findProc? n, q.findProc? (rename n) with
  | some a, some b => Agrees rename names a b
  | _, _ => False

instance (p q : Checked) (rename : Renaming) (names : List String) (n : String) :
    Decidable (entry p q rename names n) := by
  unfold entry
  split <;> infer_instance

abbrev Valid (p q : Checked) (rename : Renaming) (names : List String) : Prop :=
  ∀ n ∈ names, entry p q rename names n

variable {p q : Checked} {rename : Renaming} {names : List String}

theorem Valid.pair (valid : Valid p q rename names) (h : n ∈ names) :
    ∃ a b, p.findProc? n = some a ∧ q.findProc? (rename n) = some b ∧ Agrees rename names a b := by
  have found := valid n h
  unfold entry at found
  split at found
  · exact ⟨_,_,by assumption,by assumption,found⟩
  · contradiction

theorem Agrees.fetch (same : Agrees rename names a b) (pc : Nat) :
    b.code[pc]? = a.code[pc]?.map (instruction rename) := by
  rw [same.2.2.2.2.1, Array.getElem?_map]

private theorem Agrees.called {pc : Nat} (h : Agrees rename names a b)
    (found : a.code[pc]? = some (.step (.call n ts args windows) yes no)) : n ∈ names := by
  apply h.2.2.2.2.2 n
  apply List.mem_filterMap.mpr
  refine ⟨.step (.call n ts args windows) yes no, ?_, rfl⟩
  apply List.mem_of_getElem?
  simpa using found

inductive Frames (rename : Renaming) (names : List String) : Frame → Frame → Prop
  | here (same : Agrees rename names a b) : Frames rename names ⟨a,pc,s⟩ ⟨b,pc,s⟩

inductive Saves (rename : Renaming) (names : List String) : List Continuation → List Continuation → Prop
  | empty : Saves rename names [] []
  | push (current : Frames rename names f g) (saved : Saves rename names ks ls) :
      Saves rename names (⟨f,args,parents,yes,no⟩::ks) (⟨g,args,parents,yes,no⟩::ls)

private def unwind (m : Memory) (k : Continuation) :=
  k.caller.slots.foldr (fun s acc => s.elim acc (fun v => release v acc)) m

private theorem Saves.unwind_eq (s : Saves rename names ks ls) (mem : Memory) :
    ks.foldl unwind mem = ls.foldl unwind mem := by
  induction s generalizing mem with
  | empty => rfl
  | push h _ ih => cases h; exact ih _

inductive Steps (rename : Renaming) (names : List String) : Result Next → Result Next → Prop
  | error : Steps rename names (.error msg) (.error msg)
  | fault : Steps rename names (.ok (.stop (.fault left) m)) (.ok (.stop (.fault right) m))
  | returned : Steps rename names (.ok (.stop (.returned ok slots) m)) (.ok (.stop (.returned ok slots) m))
  | next (current : Frames rename names f g) (saved : Saves rename names ks ls) :
      Steps rename names (.ok (.next f ks m)) (.ok (.next g ls m))

/-- One ordinary Reference step, including both window outcomes and fault
    unwinding. Calls enter corresponding frames with the very same arguments. -/
theorem advance_related (valid : Valid p q rename names)
    (cur : Frames rename names f g) (saved : Saves rename names ks ls) :
    Steps rename names (advance p policy f ks mem) (advance q policy g ls mem) := by
  cases cur with
  | @here a b pc slots h =>
    have fetched := h.fetch pc
    cases ins : a.code[pc]? with
    | none =>
      simp only [ins, Option.map_none] at fetched
      simp only [advance, ins, fetched]
      exact .error
    | some op =>
      rw [ins] at fetched
      change b.code[pc]? = some (instruction rename op) at fetched
      cases op with
      | fault =>
        simp only [instruction] at fetched
        simp only [advance, ins, fetched]
        change Steps rename names (.ok (.stop (.fault _) (ks.foldl unwind _)))
          (.ok (.stop (.fault _) (ls.foldl unwind _)))
        rw [saved.unwind_eq]
        exact .fault
      | jump dst =>
        simp only [instruction] at fetched
        simp only [advance, ins, fetched]
        exact .next (.here h) saved
      | ret ok =>
        simp only [instruction] at fetched
        simp only [advance, ins, fetched]
        cases saved with
        | empty => exact .returned
        | push held rest => cases held with | here caller => exact .next (.here caller) rest
      | step op yes no =>
        have ordinary : Steps rename names
            (do let e ← runOp policy slots mem op; return .next ⟨a,if e.ok then yes else no,e.slots⟩ ks e.mem)
            (do let e ← runOp policy slots mem op; return .next ⟨b,if e.ok then yes else no,e.slots⟩ ls e.mem) := by
          cases runOp policy slots mem op
          · exact .error
          · exact .next (.here h) saved
        cases op <;> try simpa only [advance, ins, fetched, instruction] using ordinary
        case call name ts args windows =>
          obtain ⟨l,r,source,moved,match_⟩ := valid.pair (h.called ins)
          have lNative := Option.isNone_iff_eq_none.mp match_.2.1
          have rNative := Option.isNone_iff_eq_none.mp match_.2.2.1
          simp only [advance, ins, fetched, instruction, findProc, source, moved]
          cases prepared : prepareCall slots args windows with
          | error _ => exact .error
          | ok values =>
            cases values with
            | none => exact .next (.here h) saved
            | some values =>
              rcases values with ⟨vals, parents⟩
              simp only [bind, Except.bind, lNative, rNative, Option.isSome_none, Bool.false_eq_true,
                ↓reduceIte, pure, Except.pure, frame]
              rw [entrySlots_eq match_.2.2.2.1 vals]
              exact .next (.here match_) (.push (.here h) saved)

/-- Moving a definition changes its location in a fault diagnostic. Preserve
    the fault, the final memory and every slot of either ordinary return. -/
def observation : Result (Stop × Memory) → Result (Option (Bool × Slots) × Memory)
  | .error msg => .error msg
  | .ok (.fault _, m) => .ok (none, m)
  | .ok (.returned ok s, m) => .ok (some (ok,s), m)

theorem execution (valid : Valid p q rename names)
    (cur : Frames rename names f g) (saved : Saves rename names ks ls) (fuel : Nat) :
    observation (exec p policy fuel f ks mem) = observation (exec q policy fuel g ls mem) := by
  induction fuel generalizing f g ks ls mem with
  | zero => rfl
  | succ fuel ih =>
    have related := advance_related (policy := policy) (mem := mem) valid cur saved
    generalize left : advance p policy f ks mem = l at related
    generalize right : advance q policy g ls mem = r at related
    cases related <;> simp only [exec, left, right, bind, Except.bind, pure, Except.pure]
    case fault => rfl
    case next frames stack => exact ih frames stack

structure Certificate (p q : Checked) (rename : Renaming) (root : String) where
  names : List String
  contains : root ∈ names
  valid : Valid p q rename names

def certify (p q : Checked) (rename : Renaming) (root : String) :
    Result (Certificate p q rename root) :=
  let names := p.procs.map (·.decl.name)
  if inside : root ∈ names then
    if valid : Valid p q rename names then .ok ⟨names,inside,valid⟩
    else
      let failed := names.find? fun n => !decide (entry p q rename names n)
      .error s!"{failed.getD root}: linked frame, instructions or call targets differ, or the body is opaque"
  else .error s!"missing source procedure '{root}'"

/-- Uniform in all Reference policies, memories, argument values and fuel.
    Matching instructions also give the same arguments, windows, and success
    and refusal PCs at each call, including recursive calls. -/
theorem Certificate.run (cert : Certificate p q rename root)
    (before : p.findProc? root = some a) (after : q.findProc? (rename root) = some b) :
    SameFrame a.decl b.decl ∧
    observation (exec p policy fuel (frame a args) [] mem) =
      observation (exec q policy fuel (frame b args) [] mem) := by
  obtain ⟨_,_,left,right,h⟩ := cert.valid.pair cert.contains
  cases Option.some.inj (before.symm.trans left)
  cases Option.some.inj (after.symm.trans right)
  have sig := h.2.2.2.1
  refine ⟨sig,execution cert.valid ?_ .empty fuel⟩
  unfold frame
  rw [entrySlots_eq sig args]
  exact .here h

end Vive.Compiler.Correspondence.Link
