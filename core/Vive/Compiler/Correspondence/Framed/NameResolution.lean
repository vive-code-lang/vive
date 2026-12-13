-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Programs

/-! Relate lexical names and capture requests to the Surface parser.
    Reads keep their bindings, and leaving a nested scope restores
    the enclosing scope while preserving emitted code and captures. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface.Frame
open Requests (merged)

def names (s : State) : Names := ⟨s.bindings, s.projections⟩

/-- A read or detached value is weaker than an edit, and an edit is
    weaker than a transfer. Closure captures record their strongest use. -/
def modeStrength : CallMode → Nat
  | .take => 3
  | .edit => 2
  | _ => 1

def strength (m : Option CallMode) := (m.map modeStrength).getD 0

private theorem merged_strength (old : Option CallMode) (request : CallMode) :
    modeStrength (merged old request) = max (strength old) (modeStrength request) := by
  cases old with
  | none => cases request <;> rfl
  | some o => cases o <;> cases request <;> rfl

private def note (s : State) (name : String) (request : CallMode) : State :=
  let old := s.captures[name]?
  let mode := merged old request
  if s.outer.contains name ∧ old != some mode then
    {s with captures := s.captures.insert name mode}
  else s

private theorem capture (s : State) : captureUse x mode s = .ok () (note s x mode) := by
  unfold captureUse
  change (if s.outer.contains x then
    (if s.captures[x]? != some (merged s.captures[x]? mode) then _ else _) else _ : Compile Unit) s = _
  simp only [note]
  by_cases outer : s.outer.contains x = true
  · by_cases different : (s.captures[x]? != some (merged s.captures[x]? mode)) = true <;>
      simp only [outer, different, Bool.false_eq_true, true_and, ↓reduceIte] <;> rfl
  · simp only [outer, Bool.false_eq_true, false_and, ↓reduceIte]
    rfl

private theorem note_names : names (note s x m) = names s ∧ (note s x m).observations = s.observations := by
  simp only [note]
  split <;> exact ⟨rfl,rfl⟩

private theorem equal_mode {x : Option CallMode} {y : CallMode} (h : ¬ (x != some y)) : x = some y := by
  cases x with
  | none => contradiction
  | some a => cases a <;> cases y <;> first | rfl | contradiction

theorem captureUse_strength {name : String} (run : captureUse name mode s = .ok () t) (key : String) :
    strength t.captures[key]? =
      if name = key ∧ name ∈ s.outer then max (strength s.captures[key]?) (modeStrength mode)
      else strength s.captures[key]? := by
  rw [capture] at run
  cases (EStateM.Result.ok.inj run).2
  by_cases outer : name ∈ s.outer
  · have found := Std.HashSet.mem_iff_contains.mp outer
    simp only [note, found, outer, true_and, and_true]
    by_cases same : name = key
    · subst key
      simp only [↓reduceIte]
      rw [← merged_strength]
      split
      · simp [strength]
      · rename_i equal
        exact congrArg strength (equal_mode equal)
    · simp only [same, ↓reduceIte]
      split <;> simp [Std.HashMap.getElem?_insert, same]
  · have missing : ¬s.outer.contains name := fun h => outer (Std.HashSet.mem_iff_contains.mpr h)
    simp only [note, missing, outer, Bool.false_eq_true, and_false, false_and, ↓reduceIte]

/-- A read may strengthen a capture. It keeps the bindings and task
    observations for later operands. Without observations it always succeeds. -/
def Reads (p : Compile α) (f : Names → α) : Prop :=
  ∀ s, match p s with
  | .ok a t => a = f (names s) ∧ names t = names s ∧ t.observations = s.observations
  | .error .. => s.observations.isEmpty = false

private theorem Reads.bind {g : α → Names → β} (h : Reads p f) (k : ∀ a, Reads (q a) (g a)) :
    Reads (p >>= q) (fun n => g (f n) n) := by
  intro s
  specialize h s
  simp only [Bind.bind, EStateM.bind]
  cases run : p s <;> rw [run] at h
  · rename_i a u
    obtain ⟨rfl,sc,tasks⟩ := h
    simpa only [sc,tasks] using k (f (names s)) u
  · exact h

private theorem Reads.pure (a : α) : Reads (pure a) (fun _ => a) := fun _ => ⟨rfl,rfl,rfl⟩

private theorem Reads.mapM (f : α → Compile β) (g : α → Names → β) (h : ∀ x, Reads (f x) (g x)) (xs : List α) :
    Reads (xs.mapM f) (fun n => xs.map (fun x => g x n)) := by
  induction xs with
  | nil => exact Reads.pure _
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (h x).bind fun a => ih.bind fun rest => Reads.pure (a :: rest)

theorem path_names (s : State) (word : String) :
    s.path word = (names s).place word := by
  unfold State.path Names.place
  change (names s).project _ = _
  congr 1
  simp only [names, Names.rename, Names.binding?, State.binding?]
  cases h : s.bindings[word]? with
  | some x => rfl
  | none =>
    cases word.contains '.' with
    | false => rfl
    | true =>
      cases word.splitOn "." with
      | nil => rfl
      | cons root rest => cases hb : s.bindings[root]? <;> simp [hb, Id.run]

/-- A scoped field refers to its physical root, even if a lexical
    binding of the same spelling would rename that root. -/
theorem bindPlace_path (s : State) (alias : String) (target : Surface.NamedPlace) :
    (s.bindPlace alias target).path alias = (names s).project target.spelling := by
  have bound : (names (s.bindPlace alias target)).bindings[alias]? = some target.spelling := by
    simp [names, State.bindPlace]
  rw [path_names, Names.bound_place _ bound]
  rfl

/-- An ordinary read succeeds exactly when the resolved place is not
    a task observation. `await` consumes observations. -/
theorem resolve_ordinary (word : String) (s : State) :
    match resolve word s with
    | .ok a t => a = (names s).place word ∧ names t = names s ∧ t.observations = s.observations ∧
        s.observations.contains a = false
    | .error .. => s.observations.contains ((names s).place word) := by
  rw [← path_names]
  simp only [resolve, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  by_cases seen : s.observations.contains (s.path word) = true
  · have busy := Std.HashMap.isEmpty_eq_false_iff_exists_contains_eq_true.mpr ⟨_,seen⟩
    simp only [busy, seen, Bool.not_false, Bool.true_and, ↓reduceIte, EStateM.bind]
    cases peek s <;> exact trivial
  · by_cases empty : s.outer.isEmpty = true <;> simp [empty, seen, EStateM.bind, EStateM.pure, capture, note_names]

theorem resolve_reads (word : String) : Reads (resolve word) (·.place word) := by
  intro s
  have h := resolve_ordinary word s
  cases run : resolve word s <;> rw [run] at h
  · exact ⟨h.1,h.2.1,h.2.2.1⟩
  · exact Std.HashMap.isEmpty_eq_false_iff_exists_contains_eq_true.mpr ⟨_,h⟩

private def window (base : String) (coords : List String) : Compile String := do
  let xs ← coords.mapM resolve
  return (← resolve base) ++ "[" ++ ",".intercalate xs ++ "]"

private theorem window_reads (base : String) (coords : List String) :
    Reads (window base coords) (fun n => n.place base ++ "[" ++ ",".intercalate (coords.map n.place) ++ "]") :=
  (Reads.mapM resolve _ resolve_reads coords).bind fun _ => (resolve_reads base).bind fun _ => Reads.pure _

theorem argument_reads (word : String) : Reads (resolveArgument word) (·.argument word) := by
  intro s
  have plain := resolve_reads word s
  unfold resolveArgument mapArgument Names.argument
  generalize word.splitOn "[" = xs
  rcases xs with _|⟨base, _|⟨rest, _|_⟩⟩ <;> try exact plain
  by_cases closed : rest.endsWith "]" = true <;> simp only [closed, Bool.false_eq_true, ↓reduceIte]
  · exact window_reads base _ s
  · exact plain

/-- Reading a list of call operands never changes the environment used
    for later positions, including a window's index and count. -/
theorem arguments_read (words : List String) :
    Reads (words.mapM resolveArgument) (fun n => words.map n.argument) :=
  Reads.mapM resolveArgument _ argument_reads words

private def enter (s : State) : State := {s with scope := {}, nested := true}

private def leave (parent child : State) : State :=
  {child with bindings := parent.bindings, scope := parent.scope, nested := parent.nested
              closing := parent.closing, recoveryLabel := parent.recoveryLabel, calls := parent.calls, localCalls := parent.localCalls
              cursor := {child.cursor with placeNames := parent.cursor.placeNames, fieldNames := parent.cursor.fieldNames,
                                           values? := parent.cursor.values?}}

private theorem scoped_eq (body : Compile α) (s : State) :
    withScope body s = match body (enter s) with
      | .ok value child => .ok value (leave s child)
      | .error e child => .error e child := by
  change EStateM.bind body (fun x => do modify (leave s); pure x) (enter s) = _
  simp only [EStateM.bind]
  cases body (enter s) <;> rfl

/-- An explicit binding, a locally lifted call and a refusal handler
    are scoped. Only the declarations visible to the parent resume.
    Located lines emitted in the block and physical slot allocations
    remain in the enclosing procedure. -/
theorem scope_restored (body : Compile α) (ran : withScope body s = .ok value t) :
    ∃ inner, body {s with scope := {}, nested := true} = .ok value inner ∧
      t.bindings = s.bindings ∧ t.scope = s.scope ∧ t.cursor.placeNames = s.cursor.placeNames ∧
      t.cursor.fieldNames = s.cursor.fieldNames ∧ t.nested = s.nested ∧
      t.recoveryLabel = s.recoveryLabel ∧ t.calls = s.calls ∧ t.localCalls = s.localCalls ∧
      t.lines = inner.lines ∧ t.locals = inner.locals ∧ t.captures = inner.captures ∧
      t.closing = s.closing ∧ t.lastClose = inner.lastClose := by
  rw [scoped_eq] at ran
  split at ran
  · rename_i x child got
    cases ran
    exact ⟨child, got, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · contradiction

theorem operands_read (words : List String) : Reads (resolveOperands words) (·.operands words) := by
  unfold resolveOperands Names.operands
  apply Reads.mapM
  rintro ⟨w, i⟩
  dsimp only
  split
  · exact Reads.pure w
  · exact argument_reads w

/-- A source-selected field, tag or layout survives lexical resolution,
    including when its spelling is also bound as a shadowed local. -/
theorem selector_kept (keep : Source.selector (words.headD "") i = true)
    (run : resolveOperands words s = .ok args t) : args[i]? = words[i]? := by
  have h := operands_read words s
  rw [run] at h
  rw [h.1]
  simp only [Names.operands, List.getElem?_map, List.getElem?_zipIdx]
  simp at keep
  cases words[i]? <;> simp [keep]

theorem ref_field_read (dst src field : String) :
    Reads (resolveOperands ["ref.field",dst,src,field])
      (fun env => ["ref.field",env.argument dst,env.argument src,field]) :=
  operands_read _

def requests (s : State) : Requests := ⟨s.outer, s.captures⟩

/-- Registering a use in the source reader has the same effect on
    lexical capture modes as the production lookup. -/
theorem requests_eq (run : captureUse place mode s = .ok () t) :
    requests t = (requests s).add place mode := by
  rw [capture] at run
  cases (EStateM.Result.ok.inj run).2
  simp only [note, requests, Requests.add]
  split <;> rfl

/-- Both readers keep the same physical receiver, including an empty field path. -/
theorem Scope.bindPlace_agrees (scope : Scope) (frame : Surface.Frame.State)
    (env : scope.names = Framed.names frame) (syntax_ : scope.fieldNames = frame.cursor.fieldNames) :
    (scope.bindPlace key target).names = Framed.names (frame.bindPlace key target) ∧
    (scope.bindPlace key target).fieldNames = (frame.bindPlace key target).cursor.fieldNames := by
  simp only [Scope.bindPlace, env, syntax_, Framed.names, Surface.Frame.State.bindPlace, and_self]

end Vive.Compiler.Correspondence.Framed
