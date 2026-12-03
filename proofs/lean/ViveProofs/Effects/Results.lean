-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Bounds

/-! Properties of the actual returned module and its checked signature table. -/
namespace ViveProofs.Effects
open Vive.Surface Vive.Surface.Effects

inductive Path (m : CheckedModule) : String → String → Prop where
  | here : Path m n n
  | step (edge : Calls m n k) (tail : Path m k t) : Path m n t

theorem Path.requires (path : Path m n t) (authority : Required m t) : Required m n := by
  induction path with
  | here => exact authority
  | step h _ ih => exact .caller h (ih authority)

theorem required_iff : Required m n ↔ ∃ t, Path m n t ∧ Direct m t := by
  constructor
  · intro req
    induction req with
    | direct h => exact ⟨_,.here,h⟩
    | caller edge _ ih =>
      obtain ⟨t,path,seed⟩ := ih
      exact ⟨t,.step edge path,seed⟩
  · rintro ⟨_,path,seed⟩
    exact path.requires (.direct seed)

theorem component (a : Path m n k) (b : Path m k n) : Required m n ↔ Required m k :=
  ⟨b.requires,a.requires⟩

/-- A declaration with an upper bound matches it exactly. In particular
    a forwarded public name keeps its bound after physical privatization. -/
theorem bounded (accepted : (check m exports).isOk) (member : f ∈ m.functions)
    (bound : Bounded exports f) : Required m f.decl.name.text ↔ Declared f :=
  ⟨fun req => (check_iff.mp accepted f member req).1 bound,
   fun dec => .direct (.inr ⟨f,member,rfl,.inr dec⟩)⟩

theorem implementation (accepted : (check m exports).isOk) (member : f ∈ m.functions) (limit : Limited f) : ¬BodyRequires m f :=
  fun need => (check_iff.mp accepted f member (need.required member)).2 limit need

theorem exported (accepted : (check m exports).isOk) (member : f ∈ m.functions)
    (publicName : f.decl.name.text ∈ exports) : Required m f.decl.name.text ↔ Declared f :=
  bounded accepted member (.inr (.inl publicName))

theorem empty_bound (accepted : (check m exports).isOk) (member : f ∈ m.functions)
    (empty : annotation f = some #[]) (path : Path m f.decl.name.text n) : ¬ Direct m n := by
  intro seed
  have dec := (bounded accepted member (.inr (.inr (by simp [empty])))).mp (path.requires (.direct seed))
  simp [Declared,empty] at dec

/-- An explicitly effectful signature is a root even if its body launches nothing. -/
theorem inherits_declared (path : Path m caller f.decl.name.text) (member : f ∈ m.functions) (dec : Declared f) :
    Required m caller :=
  path.requires (.direct (.inr ⟨f,member,rfl,.inr dec⟩))

abbrev Defined (m : CheckedModule) (n : String) := ∃ f ∈ m.functions, f.decl.name.text = n

theorem imported (absent : ¬ Defined m n) :
    Required m n ↔ ∃ sig, m.types.signatures[n]? = some sig ∧ "spawn" ∈ sig.effects := by
  constructor
  · intro req
    cases req with
    | direct root =>
      rcases root with sig | ⟨f,member,name,_⟩
      · exact sig
      · exact (absent ⟨f,member,name⟩).elim
    | caller edge _ =>
      obtain ⟨f,member,name,_⟩ := edge
      exact (absent ⟨f,member,name⟩).elim
  · exact fun h => .direct (.inl h)

noncomputable section
open Classical

/-- Each returned function reports exactly the derived spawn requirement. -/
theorem functions (ok : check m exports = .ok out) (member : f ∈ out.functions) :
    "spawn" ∈ f.effects ↔ Required m f.decl.name.text := by
  rw [(check_success.mp ok).2] at member
  obtain ⟨g,mem,rfl⟩ := Array.mem_map.mp member
  by_cases req : Required m g.decl.name.text
  · simp [reported,req]
  · simp [reported,req]
    exact fun h => req (.direct (.inr ⟨g,mem,rfl,.inl h⟩))

/-- Preserve external and unmarked signatures, including unrelated metadata. -/
def updated (m : CheckedModule) (n : String) (sig : FunctionType) :=
  if Required m n ∧ Defined m n then {sig with effects := #["spawn"]} else sig

private theorem mark_all (fs : List CheckedFunction) (table : Signatures) :
    (fs.foldl (report m) table)[n]? = if Required m n ∧ ∃ f ∈ fs, f.decl.name.text = n
      then table[n]?.map (fun s => {s with effects := #["spawn"]}) else table[n]? := by
  induction fs generalizing table with
  | nil => simp
  | cons f fs ih =>
    rw [List.foldl_cons,ih]
    by_cases name : f.decl.name.text = n
    · by_cases needed : Required m n
      · by_cases more : ∃ g ∈ fs, g.decl.name.text = n <;>
          simp [report,needed,name,more,Std.HashMap.getElem?_modify]
        rfl
      · simp [report,needed,name]
    · by_cases marked : Required m f.decl.name.text <;>
        simp [report,marked,name,Std.HashMap.getElem?_modify]

theorem signatures (ok : check m exports = .ok out) (n : String) :
    out.types.signatures[n]? = (m.types.signatures[n]?).map (updated m n) := by
  rw [(check_success.mp ok).2]
  simp only [publication,← Array.foldl_toList,mark_all,Array.mem_toList]
  change (if Required m n ∧ Defined m n then _ else _) = _
  cases m.types.signatures[n]? <;> by_cases h : Required m n ∧ Defined m n <;> simp [updated,h]

theorem signature (ok : check m exports = .ok out) (sig : out.types.signatures[n]? = some q) :
    "spawn" ∈ q.effects ↔ Required m n := by
  rw [signatures ok n] at sig
  cases found : m.types.signatures[n]? with
  | none => simp [found] at sig
  | some s =>
    rw [found] at sig
    cases Option.some.inj sig
    by_cases local_ : Defined m n
    · by_cases req : Required m n
      · simp [updated,req,local_]
      · simp [updated,req]
        exact fun h => req (.direct (.inl ⟨s,found,h⟩))
    · simp [updated,local_,imported local_,found]

end
end ViveProofs.Effects
