-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Assembly.Plan
import ViveProofs.Parser.Family.Bindings

/-! A successful assembly plan can be rebound at any origin.
    Every admitted hole needs a usable value in the new environment.
    The original source partition still covers the same scalars. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (RowOrigin expandLine)
open Std (HashMap)
namespace Assembly

def Subsumes (env dstEnv : HashMap String String) :=
  ∀ name value, Bound env name value → ∃ value', Bound dstEnv name value'

theorem Parts.rebind (src : Parts false path line env col text (.ok ps)) (bind_ : Subsumes env dstEnv) :
    ∃ parts, Parts false file ln dstEnv col text (.ok parts) := by
  generalize eq : Except.ok ps = out at src
  induction src generalizing ps with
  | end_ => exact ⟨_,.end_⟩
  | invalid => contradiction
  | @literal _ _ _ tail plain _ ih =>
    cases tail with
    | error => contradiction
    | ok rest =>
      obtain ⟨_,ok⟩ := ih rfl
      exact ⟨_,.literal (env:=dstEnv) plain ok⟩
  | @parameter _ _ _ _ _ tail hole argument _ ih =>
    cases tail with
    | error => contradiction
    | ok more =>
      obtain ⟨_,ok⟩ := ih rfl
      obtain ⟨_,replacement⟩ := bind_ _ _ argument
      exact ⟨_,.parameter hole replacement ok⟩

theorem Plan.rebind (src : Plan path srcOrigin row k env pad ps) (bind_ : Subsumes env dstEnv) :
    ∃ parts, Plan file dstOrigin row indent dstEnv padding_ parts := by
  cases src with
  | regular plain => exact ⟨_,.regular plain⟩
  | interpolated payload parts =>
    obtain ⟨_,ok⟩ := parts.rebind bind_
    exact ⟨_,.interpolated payload ok⟩

/-- The symbolic value of a formal is its identifier in each supported spelling. -/
def formals (names : Array String) :=
  HashMap.ofList (names.toList.zip (names.map Vive.Surface.Frame.Family.unbraced).toList)

def Supports (names : Array String) (env : HashMap String String) :=
  ∀ name, ("{" ++ name ++ "}") ∈ names.toList ∨ name ∈ names.toList ∨
    ("`" ++ name ++ "`") ∈ names.toList → ∃ v, Bound env name v

theorem Supports.subsumes (h : Supports names env) (distinct : names.toList.Nodup) :
    Subsumes (formals names) env := by
  intro name value used
  have key_in (key value : String) (hit : (formals names)[key]? = some value) : key ∈ names.toList := by
    have same : (names.map Vive.Surface.Frame.Family.unbraced).toList.length = names.toList.length := by simp
    obtain ⟨_,mem,_⟩ := ((bindings distinct same).2 key value).mp hit
    exact List.mem_of_getElem? mem
  obtain ⟨raw,hit,_⟩ := Option.map_eq_some.mp used.1
  cases braced : (formals names)["{" ++ name ++ "}"]? with
  | some x => exact h name (.inl (key_in _ x braced))
  | none =>
    cases bare : (formals names)[name]? with
    | some x => exact h name (.inr (.inl (key_in name x bare)))
    | none =>
      exact h name (.inr (.inr (key_in _ raw (by simpa [braced,Vive.Surface.Frame.Family.explicit?,bare] using hit))))

def Symbolic (names : Array String) (row : String) :=
  ∃ ps, Plan "" {number:=1} row 0 (formals names) "" ps

theorem Symbolic.fills (ok : Symbolic names row) (h : Supports names env) (distinct : names.toList.Nodup)
    (o : RowOrigin) (file pad : String) :
    ∃ out, expandLine file o row indent env pad = .ok out ∧ Rendered file o row indent env pad out := by
  obtain ⟨_,plan⟩ := ok
  obtain ⟨parts,spec⟩ := plan.rebind (h.subsumes distinct) (dstOrigin:=o) (file:=file) (indent:=indent) (padding_:=pad)
  let reading : Rendered file o row indent env pad (parts.foldl Diagnostics.Substitution.emit ⟨"",o⟩) := ⟨parts,spec,rfl⟩
  exact ⟨_,rendered_iff.mpr reading,reading⟩

private theorem symbolic_iff :
    (expandLine "" {number:=1} row 0 (formals names) "").isOk ↔ Symbolic names row := by
  constructor
  · intro ok
    cases e : expandLine "" {number:=1} row 0 (formals names) "" with
    | error => rw [e] at ok; cases ok
    | ok out =>
      obtain ⟨parts,spec,_⟩ := rendered_iff.mp e
      exact ⟨parts,spec⟩
  · rintro ⟨parts,h⟩
    let seed : RowOrigin := {number:=1}
    let shape : Rendered "" seed row 0 (formals names) "" (parts.foldl Diagnostics.Substitution.emit ⟨"",seed⟩) :=
      ⟨parts,h,rfl⟩
    rw [rendered_iff.mpr shape]
    rfl

instance : Decidable (Symbolic names text) := decidable_of_iff _ symbolic_iff

end Assembly

end ViveProofs.Parser.Family
