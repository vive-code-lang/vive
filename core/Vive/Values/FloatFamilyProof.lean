import Vive.Values.Check.Parameters

/-! Selection of the two concrete procedures checked for a private float family. -/
namespace Vive.Values.FloatFamilies

private theorem successBind {ε α β : Type} {source : Except ε α} {k : α → Except ε β} {b : β}
    (h : (source >>= k) = .ok b) : ∃ a, source = .ok a ∧ k a = .ok b := by
  cases source with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem successAt {α : Type} {source : Result α} {v : α} {location : String}
    (h : problemAt location source = .ok v) : source = .ok v := by
  cases source with
  | error _ => cases h
  | ok a => exact h

private def slotAt (t : String) (w : IEEE.Precision) (s : Slot) : Slot :=
  { s with ty := s.ty.subst [(t, .fp w)] }

/-- Exact slot substitution retains all other fields, including the association with a borrowed view. -/
structure Matches (d : Proc) (parameter : String) (w : IEEE.Precision) (p : Proc) : Prop where
  instanceName : p.name = d.floatInstanceName w
  arguments : p.args = d.args.map (slotAt parameter w)
  locals : p.locals = d.locals.map (slotAt parameter w)
  origin : p.origin = d.origin
  privateScope : p.isPrivate = d.isPrivate
  success : p.yes = d.yes
  refusal : p.no = d.no
  labels : p.labels = d.labels
  noTypeArguments : p.params = []
  ordinary : p.floatFamily = false

/-- A pre-resolved call keeps the caller's lexical choices. Otherwise the type
    arguments are read from the authored call. Other instructions have none. -/
def sourceArguments (params : List String) (line : Line) : Result (Option (List Ty)) := do
  if line.resolvedCall.isSome then return line.resolvedCall
  let "call" :: target :: _ := line.words | return none
  problemAt line.location do
    let (_, args) ← nameArg target
    return some (← args.mapM (parseTy params))

/-- The specified output is the original line, including its literal data and
    source location, with only its lexical call arguments specialized. -/
def lineAtWidth (params : List String) (t : String) (w : IEEE.Precision) (line : Line) : Result Line := do
  let args ← sourceArguments params line
  return { line with resolvedCall := args.map (fun ts => ts.map (·.subst [(t, .fp w)])) }

/-- The lexical callback of floatImplementations, used to relate its successful traversal to lineAtWidth. -/
private def prepareLine (params : List String) (line : Line) : Result Line := do
  if line.resolvedCall.isSome then return line
  let "call" :: target :: _ := line.words | return line
  problemAt line.location do
    let (_, args) ← nameArg target
    return { line with resolvedCall := some (← args.mapM (parseTy params)) }

private def specializeLine (t : String) (w : IEEE.Precision) (line : Line) : Line :=
  match line.resolvedCall with
  | none => line
  | some ts => { line with resolvedCall := some (ts.map (·.subst [(t, .fp w)])) }

private theorem lineSpecification (params : List String) (t : String) (w : IEEE.Precision) (line : Line) :
    lineAtWidth params t w line = specializeLine t w <$> prepareLine params line := by
  rcases line with ⟨loc, words, cached, table⟩
  cases cached with
  | some ts => rfl
  | none =>
    cases words with
    | nil => rfl
    | cons op rest =>
      cases rest with
      | nil => by_cases h : op = "call" <;> simp [lineAtWidth, sourceArguments, prepareLine, specializeLine, h]
      | cons target rest =>
        by_cases h : op = "call"
        · subst op
          cases hn : nameArg target with
          | error e => simp [lineAtWidth, sourceArguments, prepareLine, problemAt, hn, Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
          | ok pair =>
            rcases pair with ⟨name, args⟩
            cases ha : args.mapM (parseTy params) <;>
              simp [lineAtWidth, sourceArguments, prepareLine, specializeLine, problemAt, hn, ha,
                Functor.map, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
        · simp [lineAtWidth, sourceArguments, prepareLine, specializeLine, h]

private theorem listMapM_success (f : α → Result β) (xs : List α) (ys : List β)
    (h : xs.mapM f = .ok ys) : xs.map f = ys.map Except.ok := by
  induction xs generalizing ys with
  | nil =>
    have empty : (Except.ok ([] : List β) : Result (List β)) = .ok ys := by
      simpa only [List.mapM_nil] using h
    cases empty
    rfl
  | cons x xs ih =>
    cases hx : f x with
    | error e => simp [List.mapM_cons, hx, Bind.bind, Except.bind] at h
    | ok y =>
      cases hr : xs.mapM f with
      | error e => simp [List.mapM_cons, hx, hr, Bind.bind, Except.bind] at h
      | ok rest =>
        have eq : y :: rest = ys := by
          simpa [List.mapM_cons, hx, hr, Bind.bind, Except.bind, Pure.pure, Except.pure] using h
        subst ys
        simp [hx, ih rest hr]

private theorem arrayMapM_success (f : α → Result β) (xs : Array α) (ys : Array β)
    (h : xs.mapM f = .ok ys) : xs.toList.map f = ys.toList.map Except.ok := by
  rcases xs with ⟨xs⟩
  rcases ys with ⟨ys⟩
  rw [List.mapM_toArray] at h
  cases hx : xs.mapM f with
  | error e => simp [hx, Functor.map, Except.map] at h
  | ok result =>
    have equal : result = ys := by simpa [hx, Functor.map, Except.map] using h
    subst ys
    exact listMapM_success f xs result hx

private theorem mappedBody (params : List String) (t : String) (w : IEEE.Precision) (input prepared : Array Line)
    (h : input.mapM (prepareLine params) = .ok prepared) :
    input.toList.map (lineAtWidth params t w) = (prepared.map (specializeLine t w)).toList.map Except.ok := by
  have each := arrayMapM_success (prepareLine params) input prepared h
  have lifted := congrArg (List.map (Functor.map (specializeLine t w))) each
  have spec : lineAtWidth params t w = fun l => specializeLine t w <$> prepareLine params l :=
    funext (lineSpecification params t w)
  rw [spec]
  simpa [List.map_map, Function.comp_def, Functor.map, Except.map] using lifted

private theorem emittedBodies (scope : ProcedureScope) (d : Proc) (bodies : List Proc)
    (h : Check.floatImplementations scope d = .ok bodies) :
    ∃ t p32 p64 prepared, d.params = [t] ∧ bodies = [p32, p64] ∧
      Matches d t .binary32 p32 ∧ Matches d t .binary64 p64 ∧
      d.body.mapM (prepareLine d.params) = .ok prepared ∧
      p32.body = prepared.map (specializeLine t .binary32) ∧
      p64.body = prepared.map (specializeLine t .binary64) := by
  unfold Check.floatImplementations at h
  obtain ⟨t, ht, h⟩ := successBind h
  obtain ⟨lines, prepared, h⟩ := successBind h
  have params : d.params = [t] := by
    obtain ⟨_, _, h₁⟩ := successBind (successAt ht)
    by_cases admitted : (d.isPrivate && d.keyParams.isEmpty && d.orderParams.isEmpty &&
        d.foreignSymbol.isNone && d.byteMap.isNone && d.tabulate.isNone) = true
    · simp only [admitted, if_true, pure_bind] at h₁
      cases shape : d.params with
      | nil => simp [shape] at h₁
      | cons a rest =>
        cases rest with
        | cons _ _ => simp [shape] at h₁
        | nil =>
          simp only [shape] at h₁
          obtain ⟨_, _, ret⟩ := successBind h₁
          have eq : a = t := Except.ok.inj ret
          exact congrArg (fun name => [name]) eq
    · simp [admitted] at h₁
      cases h₁
  cases h
  exact ⟨t, _, _, lines, params, rfl, by constructor <;> rfl, by constructor <;> rfl, prepared, rfl, rfl⟩

/-- Both widths retain their own signatures and the authored instruction order.
    Words, locations and literal tables stay identical. Only lexical call
    arguments are substituted with the selected width. -/
theorem materializedBodies (scope : ProcedureScope) (d : Proc) (bodies : List Proc)
    (h : Check.floatImplementations scope d = .ok bodies) :
    ∃ t p32 p64, d.params = [t] ∧ bodies = [p32, p64] ∧
      Matches d t .binary32 p32 ∧ Matches d t .binary64 p64 ∧
      d.body.toList.map (lineAtWidth d.params t .binary32) = p32.body.toList.map Except.ok ∧
      d.body.toList.map (lineAtWidth d.params t .binary64) = p64.body.toList.map Except.ok := by
  obtain ⟨t, p32, p64, lines, params, order, at32, at64, prepared, body32, body64⟩ := emittedBodies scope d bodies h
  refine ⟨t, p32, p64, params, order, at32, at64, ?_, ?_⟩
  · rw [body32]
    exact mappedBody d.params t .binary32 d.body lines prepared
  · rw [body64]
    exact mappedBody d.params t .binary64 d.body lines prepared

theorem materialized (scope : ProcedureScope) (d : Proc) (bodies : List Proc)
    (h : Check.floatImplementations scope d = .ok bodies) :
    ∃ t p32 p64, d.params = [t] ∧ bodies = [p32, p64] ∧
      Matches d t .binary32 p32 ∧ Matches d t .binary64 p64 := by
  obtain ⟨t, p32, p64, _, params, order, at32, at64, _, _, _⟩ := emittedBodies scope d bodies h
  exact ⟨t, p32, p64, params, order, at32, at64⟩

theorem distinctNames (d : Proc) : d.floatInstanceName .binary32 ≠ d.floatInstanceName .binary64 := by
  intro h
  have data : (d.name ++ "@").data ++ ['f','3','2'] =
      (d.name ++ "@").data ++ ['f','6','4'] := congrArg String.data h
  have letters := List.append_cancel_left data
  cases letters

/-- Lookup by the compiler's concrete call name selects the correctly substituted procedure. -/
theorem lookupAtWidth (scope : ProcedureScope) (d : Proc) (bodies : List Proc)
    (h : Check.floatImplementations scope d = .ok bodies) :
    ∃ t, d.params = [t] ∧ ∀ w, ∃ p,
      bodies.find? (fun b => b.name == d.floatInstanceName w) = some p ∧ Matches d t w p := by
  obtain ⟨t, a, b, param, rfl, ha, hb⟩ := materialized scope d bodies h
  refine ⟨t, param, ?_⟩
  intro w
  cases w with
  | binary32 =>
    exact ⟨a, by simp [List.find?, ha.instanceName], ha⟩
  | binary64 =>
    have different : (d.floatInstanceName .binary32 == d.floatInstanceName .binary64) = false :=
      beq_eq_false_iff_ne.mpr (distinctNames d)
    exact ⟨b, by simp [List.find?, ha.instanceName, hb.instanceName, different], hb⟩

end Vive.Values.FloatFamilies
