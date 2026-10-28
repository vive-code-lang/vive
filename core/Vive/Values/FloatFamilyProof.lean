import Vive.Values.Check.Resolve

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

theorem materialized (scope : ProcedureScope) (d : Proc) (bodies : List Proc)
    (h : Check.floatImplementations scope d = .ok bodies) :
    ∃ t p32 p64, d.params = [t] ∧ bodies = [p32, p64] ∧
      Matches d t .binary32 p32 ∧ Matches d t .binary64 p64 := by
  unfold Check.floatImplementations at h
  obtain ⟨t, ht, h⟩ := successBind h
  obtain ⟨lines, _, h⟩ := successBind h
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
  exact ⟨t, _, _, params, rfl, by constructor <;> rfl, by constructor <;> rfl⟩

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
