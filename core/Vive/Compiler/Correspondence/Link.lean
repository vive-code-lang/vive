-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link.Frame
import Vive.Compiler.Correspondence.Link.Pairs
import Vive.Analysis.Membership.Decide
import Vive.Compiler.Correspondence.ProviderEquality
import Vive.Core.Reference.Provider.Call

/-! Certify a change in procedure names and definition order on the reachable
    Reference graph. The same proof works across recursion and shared callees. -/
namespace Vive.Compiler.Correspondence.Link
open Core Reference Reference.Machine

def instruction (rename : Renaming) : Instr → Instr
  | .step (.call n ts args windows) yes no => .step (.call (rename n) ts args windows) yes no
  | other => other

theorem entrySlots_eq (h : SameFrame a.decl b.decl) (args : Slots) :
    entrySlots a args = entrySlots b args := by
  let init := fun (source : Option ByteSource) => (source.bind (initialView args)).map Value.byteView
  have same := congrArg (fun src : Array (Option ByteSource) => args ++ src.map init) h.2.2.2.2
  simp only [Array.map_map] at same
  exact same

/-- Direct calls in the checked frame stay inside the named subprogram. -/
abbrev Closed (code : Array Instr) (names : List String) :=
  ∀ n ∈ code.toList.filterMap target, n ∈ names

@[inline] instance (code : Array Instr) (names : List String) [DecidablePred (· ∈ names)] :
    Decidable (Closed code names) :=
  decidable_of_iff (code.all fun ins => (target ins).all fun n => decide (n ∈ names)) (by
    rw [Array.all_eq_true_iff_forall_mem]
    constructor
    · intro all n mem
      obtain ⟨ins,inside,found⟩ := List.mem_filterMap.mp mem
      simpa [found] using all ins (Array.mem_toList.mp inside)
    · intro all ins inside
      cases found : target ins with
      | none => rfl
      | some n => simpa using all n (List.mem_filterMap.mpr ⟨ins,Array.mem_toList.mpr inside,found⟩))

theorem Closed.called {pc : Nat} (ok : Closed code names)
    (found : code[pc]? = some (.step (.call n ts args windows) yes no)) : n ∈ names :=
  ok n (List.mem_filterMap.mpr ⟨_,Array.mem_toList.mpr (Array.mem_of_getElem? found),rfl⟩)

/-- The ordinary runner identifies a missing native leaf by its
    procedure name. Supplying the native instead identifies it by
    its descriptor. -/
abbrev Agrees (rename : Renaming) (names : List String) (a b : CheckedProc) (fixedNativeNames := true) : Prop :=
  b.decl.name = rename a.decl.name ∧
  a.decl.nativeLeaf = b.decl.nativeLeaf ∧
  (SameBoundary rename a.decl b.decl ∧
    (if fixedNativeNames then a.decl.nativeLeaf.isSome → a.decl.name = b.decl.name else True) ∧
    ∀ cb ∈ a.decl.callback, cb.1 ∈ names) ∧
  SameFrame a.decl b.decl ∧
  b.code = a.code.map (instruction rename) ∧
  Closed a.code names

instance (rename : Renaming) (names : List String) (a b : CheckedProc) (fixedNativeNames : Bool)
    [DecidablePred (· ∈ names)] : Decidable (Agrees rename names a b fixedNativeNames) := by
  unfold Agrees
  infer_instance

def entry (p q : Checked) (rename : Renaming) (names : List String) (n : String) (fixedNativeNames := true) : Prop :=
  match p.findProc? n, q.findProc? (rename n) with
  | some a, some b => Agrees rename names a b fixedNativeNames
  | _, _ => False

instance (p q : Checked) (rename : Renaming) (names : List String) (n : String) (fixedNativeNames : Bool)
    [DecidablePred (· ∈ names)] : Decidable (entry p q rename names n fixedNativeNames) := by
  unfold entry
  split <;> infer_instance

abbrev Valid (p q : Checked) (rename : Renaming) (names : List String) (fixedNativeNames := true) : Prop :=
  ∀ n ∈ names, entry p q rename names n fixedNativeNames

variable {p q : Checked} {rename : Renaming} {names : List String}

theorem Valid.pair (valid : Valid p q rename names fixedNativeNames) (h : n ∈ names) :
    ∃ a b, p.findProc? n = some a ∧ q.findProc? (rename n) = some b ∧ Agrees rename names a b fixedNativeNames := by
  have found := valid n h
  unfold entry at found
  split at found
  · exact ⟨_,_,by assumption,by assumption,found⟩
  · contradiction

theorem Agrees.fetch (same : Agrees rename names a b fixedNativeNames) (pc : Nat) :
    b.code[pc]? = a.code[pc]?.map (instruction rename) := by
  rw [same.2.2.2.2.1, Array.getElem?_map]

theorem Agrees.called {pc : Nat} (h : Agrees rename names a b fixedNativeNames)
    (found : a.code[pc]? = some (.step (.call n ts args windows) yes no)) : n ∈ names :=
  h.2.2.2.2.2.called found

inductive Frames (rename : Renaming) (names : List String) : Frame → Frame → (fixedNativeNames : Bool := true) → Prop
  | here (same : Agrees rename names a b fixedNativeNames) : Frames rename names ⟨a,pc,s⟩ ⟨b,pc,s⟩ fixedNativeNames

inductive SavedFrames (rename : Renaming) (names : List String) (fixedNativeNames : Bool) : List Continuation → List Continuation → Prop
  | empty : SavedFrames rename names fixedNativeNames [] []
  | push (current : Frames rename names f g fixedNativeNames) (saved : SavedFrames rename names fixedNativeNames ks ls) :
      SavedFrames rename names fixedNativeNames (⟨f,args,parents,yes,no⟩::ks) (⟨g,args,parents,yes,no⟩::ls)

abbrev Saves (rename : Renaming) (names : List String) (ks ls : List Continuation) (fixedNativeNames := true) :=
  SavedFrames rename names fixedNativeNames ks ls

namespace Saves
export SavedFrames (empty push)
end Saves

private def unwind (m : Memory) (k : Continuation) :=
  k.caller.slots.foldr (fun s acc => s.elim acc (fun v => release v acc)) m

private theorem Saves.unwind_eq (s : Saves rename names ks ls fixedNativeNames) (mem : Memory) :
    ks.foldl unwind mem = ls.foldl unwind mem := by
  induction s generalizing mem with
  | empty => rfl
  | push h _ ih => cases h; exact ih _

inductive Steps (rename : Renaming) (names : List String) : Result Next → Result Next → (fixedNativeNames : Bool := true) → Prop
  | error : Steps rename names (.error msg) (.error msg) fixedNativeNames
  | renamed : Steps rename names (.error lhs) (.error rhs) false
  | fault : Steps rename names (.ok (.stop (.fault left) m)) (.ok (.stop (.fault right) m)) fixedNativeNames
  | returned : Steps rename names (.ok (.stop (.returned ok slots) m)) (.ok (.stop (.returned ok slots) m)) fixedNativeNames
  | next (current : Frames rename names f g fixedNativeNames) (saved : Saves rename names ks ls fixedNativeNames) :
      Steps rename names (.ok (.next f ks m)) (.ok (.next g ls m)) fixedNativeNames

/-- One ordinary Reference step, including both window outcomes and fault
    unwinding. Calls enter corresponding frames with the very same arguments. -/
theorem advance_related (valid : Valid p q rename names fixedNativeNames)
    (cur : Frames rename names f g fixedNativeNames) (saved : Saves rename names ks ls fixedNativeNames) :
    Steps rename names (advance p policy f ks mem) (advance q policy g ls mem) fixedNativeNames := by
  cases cur with
  | @here a b fixedNativeNames pc slots h =>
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
          (.ok (.stop (.fault _) (ls.foldl unwind _))) fixedNativeNames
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
            (do let e ← runOp policy slots mem op; return .next ⟨b,if e.ok then yes else no,e.slots⟩ ls e.mem) fixedNativeNames := by
          cases runOp policy slots mem op
          · exact .error
          · exact .next (.here h) saved
        cases op <;> try simpa only [advance, ins, fetched, instruction] using ordinary
        case call name ts args windows =>
          obtain ⟨l,r,source,moved,match_⟩ := valid.pair (h.called ins)
          have sameNative := match_.2.1
          simp only [advance, ins, fetched, instruction, findProc, source, moved]
          cases prepared : prepareCall slots args windows with
          | error _ => exact .error
          | ok values =>
            cases values with
            | none => exact .next (.here h) saved
            | some values =>
              rcases values with ⟨vals, parents⟩
              simp only [bind, Except.bind, ←sameNative, pure, Except.pure, frame]
              by_cases native : l.decl.nativeLeaf.isSome
              · cases fixedNativeNames with
                | false => simp only [native,↓reduceIte]; exact .renamed
                | true =>
                  have key : l.decl.name = name := by
                    rw [Checked.findProc?_eq] at source
                    simpa using List.find?_some source
                  have fixed : name = rename name := by
                    rw [←key]
                    exact (match_.2.2.1.2.1 native).trans match_.1
                  simp only [native,←fixed,↓reduceIte]
                  exact .error
              · simp only [native,Bool.false_eq_true,↓reduceIte]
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

structure Certificate (p q : Checked) (rename : Renaming) (root : String) (fixedNativeNames := true) where
  names : List String
  contains : root ∈ names
  valid : Valid p q rename names fixedNativeNames

def certify (p q : Checked) (rename : Renaming) (root : String) (fixedNativeNames := true) :
    Result (Certificate p q rename root fixedNativeNames) :=
  let names := p.procs.map (·.decl.name)
  let members := Analysis.indexedMembers names.length names
  letI := Analysis.decideMembers members
  if inside : root ∈ names then do
    let failure := fun n => s!"{n}: linked frame, instructions, provider identity or call targets differ"
    let pairs ← checkPairs p q names (body := fun a b => Agrees rename names a b fixedNativeNames)
      (fun a b => if same : Agrees rename names a b fixedNativeNames then .ok ⟨same⟩
        else .error (failure a.decl.name)) failure rename
    return ⟨names,inside,fun n member => by
      obtain ⟨_,_,before,after,ok⟩ := pairs.down n member
      simpa only [entry,before,after] using ok⟩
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

/-- Transfer a single step with the same external observation. The oracle
    can carry an arbitrary event log as part of the provider state. -/
theorem provider_step (valid : Valid p q rename names fixedNativeNames)
    (cur : Frames rename names f g fixedNativeNames) (saved : Saves rename names ks ls fixedNativeNames)
    (ran : Provider.Step p policy oracle f ks mem state left final) :
    ∃ right, Provider.Step q policy oracle g ls mem state right final ∧
      Steps rename names (.ok left) (.ok right) fixedNativeNames := by
  cases ran with
  | ordinary ran =>
    have h := advance_related (policy := policy) (mem := mem) valid cur saved
    rw [ran] at h
    cases right : advance q policy g ls mem <;> rw [right] at h
    · cases h
    · exact ⟨_,.ordinary right,h⟩
  | foreign call =>
    cases cur with
    | @here a b fixedNativeNames pc slots h =>
      cases call with
      | dispatch site prepared resolved native observed =>
        obtain ⟨l,r,source,moved,same⟩ := valid.pair (h.called site)
        simp only [findProc,source,Except.ok.injEq] at resolved
        subst l
        have fetch := h.fetch pc
        dsimp only at site
        simp only [site,Option.map_some,instruction] at fetch
        refine ⟨_,.foreign (.dispatch fetch prepared (by simp only [findProc,moved]) (same.2.1.symm.trans native) observed),?_⟩
        exact .next (.here h) saved

def outcome : Stop → Option (Bool × Slots)
  | .returned ok slots => some (ok,slots)
  | .fault _ => none

theorem provider_execution (valid : Valid p q rename names fixedNativeNames)
    (cur : Frames rename names f g fixedNativeNames) (saved : Saves rename names ks ls fixedNativeNames)
    (ran : Provider.Execution p policy oracle f ks mem state result out final) :
    ∃ right, Provider.Execution q policy oracle g ls mem state right out final ∧
      outcome result = outcome right := by
  induction ran generalizing g ls with
  | stop last =>
    obtain ⟨_,other,pair⟩ := provider_step valid cur saved last
    cases pair <;> exact ⟨_,.stop other,rfl⟩
  | next first _ ih =>
    obtain ⟨_,other,pair⟩ := provider_step valid cur saved first
    cases pair with
    | next frames stack =>
      obtain ⟨_,rest,result⟩ := ih frames stack
      exact ⟨_,.next other rest,result⟩

private theorem Agrees.sourceCall {pc : Nat} (h : Agrees rename names a b fixedNativeNames)
    (site : b.code[pc]? = some (.step (.call name ts args ws) y z)) :
    ∃ n, a.code[pc]? = some (.step (.call n ts args ws) y z) ∧ name = rename n := by
  rw [h.fetch] at site
  cases first : a.code[pc]? <;> rw [first] at site
  · cases site
  · rename_i ins
    have eq : instruction rename ins = .step (.call name ts args ws) y z := Option.some.inj site
    unfold instruction at eq
    split at eq
    · cases eq
      exact ⟨_,rfl,rfl⟩
    · subst_vars
      rename_i exclude
      exact (exclude _ _ _ _ _ _ rfl).elim

/-- Transfer a single provider step from the linked graph to its original frame. -/
theorem provider_back (valid : Valid p q rename names fixedNativeNames)
    (cur : Frames rename names f g fixedNativeNames) (saved : Saves rename names ks ls fixedNativeNames)
    (ran : Provider.Step q policy oracle g ls mem state right final) :
    ∃ left, Provider.Step p policy oracle f ks mem state left final ∧
      Steps rename names (.ok left) (.ok right) fixedNativeNames := by
  cases ran with
  | ordinary ran =>
    have h := advance_related (policy := policy) (mem := mem) valid cur saved
    rw [ran] at h
    cases left : advance p policy f ks mem <;> rw [left] at h
    · cases h
    · exact ⟨_,.ordinary left,h⟩
  | foreign call =>
    cases cur with
    | @here a b fixedNativeNames pc slots h =>
      cases call with
      | dispatch site prepared resolved native observed =>
        obtain ⟨name,fetch,rfl⟩ := h.sourceCall site
        obtain ⟨l,r,source,moved,same⟩ := valid.pair (h.called fetch)
        simp only [findProc,moved,Except.ok.injEq] at resolved
        subst r
        refine ⟨_,.foreign (.dispatch fetch prepared (by simp only [findProc,source]) (same.2.1.trans native) observed),?_⟩
        exact .next (.here h) saved

private theorem provider_back_execution (valid : Valid p q rename names fixedNativeNames)
    (cur : Frames rename names f g fixedNativeNames) (saved : Saves rename names ks ls fixedNativeNames)
    (ran : Provider.Execution q policy oracle g ls mem state result out final) :
    ∃ left, Provider.Execution p policy oracle f ks mem state left out final ∧
      outcome result = outcome left := by
  induction ran generalizing f ks with
  | stop last =>
    obtain ⟨_,other,pair⟩ := provider_back valid cur saved last
    cases pair <;> exact ⟨_,.stop other,rfl⟩
  | next first _ ih =>
    obtain ⟨_,other,pair⟩ := provider_back valid cur saved first
    cases pair with
    | next frames stack =>
      obtain ⟨_,rest,result⟩ := ih frames stack
      exact ⟨_,.next other rest,result⟩

theorem Certificate.provider (cert : Certificate p q rename root fixedNativeNames)
    (before : p.findProc? root = some a) (after : q.findProc? (rename root) = some b) :
    (∃ r, Provider.Execution p policy oracle (frame a args) [] m start r final host ∧ outcome r = out) ↔
    (∃ r, Provider.Execution q policy oracle (frame b args) [] m start r final host ∧ outcome r = out) := by
  obtain ⟨_,_,left,right,h⟩ := cert.valid.pair cert.contains
  cases Option.some.inj (before.symm.trans left)
  cases Option.some.inj (after.symm.trans right)
  have same : Frames rename cert.names (frame a args) (frame b args) fixedNativeNames := by
    unfold frame; rw [entrySlots_eq h.2.2.2.1]; exact .here h
  constructor <;> rintro ⟨_,run,ok⟩
  · obtain ⟨_,other,eq⟩ := provider_execution cert.valid same .empty run
    exact ⟨_,other,eq.symm.trans ok⟩
  · obtain ⟨_,other,eq⟩ := provider_back_execution cert.valid same .empty run
    exact ⟨_,other,eq.symm.trans ok⟩

private theorem return_iff :
    (∃ r, Provider.Execution p policy oracle f [] m start r final host ∧ outcome r = some (ok,slots)) ↔
      Provider.Execution p policy oracle f [] m start (.returned ok slots) final host := by
  constructor
  · rintro ⟨r,run,seen⟩
    cases r <;> cases seen
    exact run
  · exact fun run => ⟨_,run,rfl⟩

theorem Certificate.returned (cert : Certificate p q rename root fixedNativeNames)
    (before : p.findProc? root = some a) (after : q.findProc? (rename root) = some b) :
    Provider.Execution p policy oracle (frame a args) [] m start (.returned ok slots) final host ↔
    Provider.Execution q policy oracle (frame b args) [] m start (.returned ok slots) final host :=
  return_iff.symm.trans ((cert.provider before after).trans return_iff)

end Vive.Compiler.Correspondence.Link

