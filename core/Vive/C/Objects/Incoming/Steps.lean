-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Incoming.Execution

namespace Vive.C.Objects.Incoming
open Machine (Vars Slots Bases Frame Datum view)
open Arrays (Action Elements)
variable {e : Elements} {s : Slots} {v : View}

private theorem located (read : view s i = some v) :
    s[i]? = some (some (.descriptor v)) ∨ s[i]? = some (some .emptySlice) ∧ v = ⟨0,0,0⟩ := by
  obtain ⟨u,got,end_⟩ := Option.bind_eq_some.mp read
  cases u <;> cases end_ <;> first
    | exact .inl (Option.join_eq_some.mp got)
    | exact .inr ⟨Option.join_eq_some.mp got,rfl⟩

theorem representation (v : View) (b i len : UInt64) (width : Nat) :
    (v.opening b i len width 1 .same).map Arrays.windowValue = window v i len width := by
  by_cases refused : (i > v.length || len > v.length - i) = true
  · simp [View.opening,window,refused]
  by_cases zero : len = 0
  · have z : len.toNat = 0 := by simp [zero]
    simp only [View.opening,reduceCtorEq,false_and,if_false,window,refused,Option.map_some',Arrays.windowValue,z]
    simp [zero]
  have nz : len.toNat ≠ 0 := fun h => zero (UInt64.toNat_inj.mp h)
  simp [View.opening,window,refused,Arrays.windowValue,nz,zero]

private theorem emptyWindow (i n : UInt64) (width : Nat) :
    Arrays.issued Arrays.null i n width = window ⟨0,0,0⟩ i n width := by
  unfold Arrays.issued window
  change (if (i > 0 || n > 0-i) then none else if n.toNat = 0 then some Datum.emptySlice else _) =
    if (i > 0 || n > 0-i) then none else if n.toNat = 0 then some Datum.emptySlice else _
  split <;> try rfl
  rename_i pass
  have small : i = 0 := by
    have h : ¬ i > 0 := fun e => pass (by simp [e])
    exact UInt64.toNat_inj.mp (by simpa [UInt64.lt_iff_toNat_lt] using h)
  have len : n.toNat = 0 := by simpa [small,UInt64.lt_iff_toNat_lt] using pass
  simp [len]

theorem window_step (kind : e.count = none) (src : view s e.source.slot = some v)
    (idx : (Machine.env vars s base).word x = some i) (len : (Machine.env vars s base).word a = some count) :
    localStep vars base s m (.sequence (.window dst e x a y n)) =
      match window v i count e.width with
      | none => some ⟨n,s,m⟩
      | some q => Locals.write s m dst q y := by
  change (Action.window dst e x a y n).eval vars s [] base m = _
  rcases located src with loc|⟨loc,rfl⟩
  · rw [Arrays.window_incoming kind loc idx len,←representation v (base v.region)]
    cases v.opening (base v.region) i count e.width 1 .same <;> rfl
  simp only [Action.eval,idx,len,Elements.fetch,kind,loc,bind,Option.bind,Option.join,id_eq,emptyWindow,pure]
  cases window ⟨0,0,0⟩ i count e.width <;> rfl

theorem item_step (kind : e.count = none) (src : view s e.source.slot = some v)
    (idx : (Machine.env vars s base).word x = some i) :
    localStep vars base s m (.sequence (.item dst e x y (some n))) =
      if i < v.length then Locals.write s m dst (.descriptor (item v i e.width)) y else some ⟨n,s,m⟩ := by
  change (Action.item dst e x y (some n)).eval vars s [] base m = _
  rcases located src with loc|⟨loc,rfl⟩
  · exact Arrays.item_incoming kind loc idx
  simp [Action.eval,idx,Elements.fetch,kind,loc,Arrays.null,UInt64.lt_iff_toNat_lt]

theorem copy_step (via : x.indirect) (src : view s x.slot = some v) (one : v.length = 1)
    (hit : load m v x.offset width k = some u) :
    localStep vars base s m (.copy dst x width k y) = Locals.write s m dst u y := by
  rcases located src with loc|⟨_,rfl⟩ <;> try contradiction
  obtain ⟨data,read,tail⟩ := Option.bind_eq_some.mp hit
  dsimp only at tail
  by_cases fit : v.start.toNat+x.offset+width ≤ data.size <;> simp [guard,fit,failure] at tail
  subst u
  exact Locals.copy_incoming via loc one read fit

end Vive.C.Objects.Incoming
