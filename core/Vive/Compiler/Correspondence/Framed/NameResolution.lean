-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Programs

/-! Relate lexical names and capture requests to the Surface parser.
    Reads keep their bindings, and leaving a nested scope restores
    the enclosing scope while preserving emitted code and captures. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface.Frame
open CallMode (merged)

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
  let captures := if s.outer.contains name ∧ old != some mode then s.captures.insert name mode else s.captures
  let editor? := if s.outer.contains name && request == .take then s.editor?.map (·.take name) else s.editor?
  {s with captures,editor?}

private theorem capture (s : State) : captureUse x mode s = .ok () (note s (mode.capturePlace x) mode) := by
  unfold captureUse captureAs
  change (if s.outer.isEmpty then _ else if s.outer.contains (mode.capturePlace x) then _ else _ : Compile Unit) s = _
  by_cases empty : s.outer.isEmpty = true
  · simp [note,empty,Std.HashSet.contains_of_isEmpty empty] <;> rfl
  by_cases outer : s.outer.contains (mode.capturePlace x) = true <;>
    simp [note,empty,outer,merged] <;> rfl

def Captured (s t : State) := ∃ uses, t = {s with captures := uses}

private theorem note_captured : Captured s (note s x .read) := by
  have distinct : (CallMode.read == .take) = false := rfl
  simp only [note, distinct, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_,rfl⟩

private theorem equal_mode {x : Option CallMode} {y : CallMode} (h : ¬ (x != some y)) : x = some y := by
  cases x with
  | none => contradiction
  | some a => cases a <;> cases y <;> first | rfl | contradiction

theorem captureUse_strength {place : String} (run : captureUse place mode s = .ok () t) (key : String) :
    let name := mode.capturePlace place
    strength t.captures[key]? =
      if name = key ∧ name ∈ s.outer then max (strength s.captures[key]?) (modeStrength mode)
      else strength s.captures[key]? := by
  rw [capture] at run
  cases (EStateM.Result.ok.inj run).2
  dsimp only
  generalize mode.capturePlace place = name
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

/-- A lexical operand must already exist at its source position.
    Task observations are read only by `await`. -/
def Ready (s : State) (refs : List String) :=
  ∀ w ∈ refs, s.available w (s.path w) ∧ s.observations.contains (s.path w) = false

/-- Names resolve in the original environment. Captures are the
    only part of the state a successful read can change. -/
def Reads (p : Compile α) (f : Names → α) (refs : List String) : Prop :=
  ∀ s, match p s with
  | .ok a t => a = f (names s) ∧ Captured s t ∧ Ready s refs
  | .error .. => ¬Ready s refs

private theorem Reads.bind {g : α → Names → β} (h : Reads p f xs) (k : ∀ a, Reads (q a) (g a) ys) :
    Reads (p >>= q) (fun n => g (f n) n) (xs ++ ys) := by
  intro s
  specialize h s
  simp only [Bind.bind, EStateM.bind]
  cases run : p s <;> rw [run] at h
  · rename_i a u
    obtain ⟨rfl,⟨uses,rfl⟩,ok⟩ := h
    dsimp only
    specialize k (f (names s)) {s with captures := uses}
    cases next : q (f (names s)) {s with captures := uses} <;> rw [next] at k
    · exact ⟨k.1,k.2.1,List.forall_mem_append.mpr ⟨ok,k.2.2⟩⟩
    · exact fun all => k (List.forall_mem_append.mp all).2
  · exact fun all => h (List.forall_mem_append.mp all).1

private theorem Reads.pure (a : α) : Reads (pure a) (fun _ => a) [] :=
  fun s => ⟨rfl,⟨s.captures,rfl⟩,by simp [Ready]⟩

private theorem Reads.mapM (f : α → Compile β) (g : α → Names → β)
    (h : ∀ x, Reads (f x) (g x) (refs x)) (xs : List α) :
    Reads (xs.mapM f) (fun n => xs.map (fun x => g x n)) (xs.flatMap refs) := by
  induction xs with
  | nil => exact Reads.pure _
  | cons x xs ih =>
    rw [List.mapM_cons, List.flatMap_cons, ← List.append_nil (xs.flatMap refs)]
    exact (h x).bind fun a => ih.bind fun rest => Reads.pure (a :: rest)

theorem path_names (s : State) (word : String) :
    s.path word = (names s).place word := by
  unfold State.path placePath Names.place
  change (names s).project _ = _
  congr 1
  simp only [names, Names.rename, Names.binding?]
  by_cases empty : s.bindings.isEmpty
  · cases word.splitOn "." <;> simp [empty, Std.HashMap.getElem?_of_isEmpty empty, Id.run]
  simp only [empty, Bool.false_eq_true, ↓reduceIte]
  cases h : s.bindings[word]? with
  | some _ => rfl
  | none =>
    cases word.contains '.' <;> try rfl
    cases word.splitOn "." with
    | nil => rfl
    | cons root fields => cases hb : s.bindings[root]? <;> simp [hb, Id.run]

/-- A scoped field refers to its physical root, even if a lexical
    binding of the same spelling would rename that root. -/
theorem bindPlace_path (s : State) (alias : String) (target : Surface.NamedPlace) :
    (s.bindPlace alias target).path alias = (names s).project target.spelling := by
  have bound : (names (s.bindPlace alias target)).bindings[alias]? = some target.spelling := by
    simp [names, State.bindPlace]
  rw [path_names, Names.bound_place _ bound]
  rfl

private theorem unknown_error (t : Surface.Token) (s : State) :
    ∃ e, (unknownPlace t : Compile String) s = .error e s := by
  cases h : Identifier.qualified t.operandName.text with
  | none => simp only [unknownPlace,h]; exact ⟨_,rfl⟩
  | some pair =>
    obtain ⟨family,field⟩ := pair
    simp only [unknownPlace,h,get,getThe,MonadStateOf.get,EStateM.get,Bind.bind,EStateM.bind]
    split <;> exact ⟨_,rfl⟩

theorem resolve_ordinary (word : String) : Reads (resolve word) (·.place word) [word] := by
  intro s
  simp only [resolve, readName, Bind.bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  by_cases known : s.available word (s.path word) = true
  · simp only [known, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    by_cases seen : s.observations.contains (s.path word) = true
    · have busy := Std.HashMap.isEmpty_eq_false_iff_exists_contains_eq_true.mpr ⟨_,seen⟩
      simp only [busy, seen, Bool.not_false, Bool.true_and, ↓reduceIte, EStateM.bind, EStateM.pure]
      cases peek s <;> exact fun (all : Ready s [word]) => by simpa [seen] using (all word (by simp)).2
    · have ok : Ready s [word] := by simp [Ready,known,seen]
      by_cases empty : s.outer.isEmpty = true <;> simp [empty, seen, EStateM.bind, EStateM.pure, capture,
        note_captured,ok,←path_names]
      exact ⟨s.captures,rfl⟩
  · simp only [Bool.eq_false_iff.mpr known, Bool.not_false, Bool.true_and, ↓reduceIte, EStateM.bind]
    have bad : ¬ Ready s [word] := fun all => known (all word (by simp)).1
    cases peek s with
    | error => exact bad
    | ok t q =>
      simp only [Option.getD_none]
      generalize h : (unknownPlace _ : Compile String) q = outcome
      obtain ⟨e,eq⟩ := unknown_error _ q
      rw [h] at eq
      rw [eq]
      exact bad

def argumentRefs (word : String) :=
  if word == "_" || Source.hasMarker word '%' then [] else match windowParts? word with
  | some (base,coords) => coords ++ [base]
  | none => [word]

private def window (base : String) (coords : List String) : Compile String := do
  let xs ← coords.mapM resolve
  return (← resolve base) ++ "[" ++ ",".intercalate xs ++ "]"

private theorem window_reads (base : String) (coords : List String) :
    Reads (window base coords) (fun n => n.place base ++ "[" ++ ",".intercalate (coords.map n.place) ++ "]")
      (coords ++ [base]) := by
  have indexes := Reads.mapM resolve _ resolve_ordinary coords
  rw [List.flatMap_singleton'] at indexes
  exact indexes.bind fun _ => (resolve_ordinary base).bind fun _ => Reads.pure _

theorem argument_reads (word : String) : Reads (resolveArgument word) (·.argument word) (argumentRefs word) := by
  intro s
  unfold resolveArgument mapArgument Names.argument argumentRefs
  by_cases literal : (word == "_" || Source.hasMarker word '%') = true <;> simp only [literal, Bool.false_eq_true, ↓reduceIte]
  · exact Reads.pure word s
  generalize windowParts? word = parts
  rcases parts with _ | ⟨base,coords⟩
  · exact resolve_ordinary word s
  · exact window_reads base coords s

theorem arguments_read (words : List String) :
    Reads (words.mapM resolveArgument) (fun n => words.map n.argument) (words.flatMap argumentRefs) :=
  Reads.mapM resolveArgument _ argument_reads words

/-- An explicit binding, a locally lifted call and a refusal handler
    are scoped. Only the declarations visible to the parent resume.
    Located lines emitted in the block and physical slot allocations
    remain in the enclosing procedure. -/
theorem scope_restored (body : Compile α) (ran : withScope body s = .ok value t) :
    ∃ inner, body {s with scope := {}, scopeNames := [], nested := true} = .ok value inner ∧
      t.toScope = s.toScope ∧
      t.cursor = {inner.cursor with toLexical := s.cursor.toLexical, placeVisible := s.cursor.placeVisible} ∧
      t.lines = inner.lines ∧ t.locals = inner.locals ∧ t.captures = inner.captures ∧
      t.observations = inner.observations ∧ t.lastClose = inner.lastClose := by
  simp only [withScope, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure] at ran
  cases got : body {s with scope := {}, scopeNames := [], nested := true} <;> rw [got] at ran
  · cases ran
    exact ⟨_, rfl, by simp [State.locals]⟩
  · contradiction

def operandRefs (words : List String) :=
  words.zipIdx.flatMap fun (w,i) =>
    if i == 0 || (Source.Targets.indices words).contains i || Source.operandRole words i != .place then []
    else argumentRefs w

theorem operands_read (words : List String) : Reads (resolveOperands words) (·.operands words) (operandRefs words) := by
  unfold resolveOperands Names.operands operandRefs
  apply Reads.mapM
  rintro ⟨w, i⟩
  dsimp only
  split
  · exact Reads.pure w
  · exact argument_reads w

/-- A source-selected field, tag or layout survives lexical resolution,
    including when its spelling is also bound as a shadowed local. -/
theorem selector_kept (keep : (Source.operandRole words i != .place) = true)
    (run : resolveOperands words s = .ok args t) : args[i]? = words[i]? := by
  have h := operands_read words s
  rw [run] at h
  rw [h.1]
  simp only [Names.operands, List.getElem?_map, List.getElem?_zipIdx]
  cases words[i]? <;> simp [keep]

theorem ref_field_read (dst src field : String) :
    Reads (resolveOperands ["ref.field",dst,src,field])
      (fun env => ["ref.field",env.argument dst,env.argument src,field]) (operandRefs ["ref.field",dst,src,field]) :=
  operands_read _

def requests (s : State) : Requests := ⟨s.outer, s.captures⟩

/-- Registering a use in the source reader has the same effect on
    lexical capture modes as the production lookup. -/
theorem requests_eq (run : captureUse place mode s = .ok () t) :
    requests t = (requests s).add (mode.capturePlace place) mode := by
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
