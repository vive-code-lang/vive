-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Foreign.Program

/-! Compare each pair of definition texts selected by the same
    translation unit's two target profiles. -/
namespace Vive.C.Scalar.Profiles

structure Strategy where
  Pair : Worker → Worker → Type
  plain : (w : Worker) → Pair w w
  validate : (h c : Worker) → (originals : List String := []) → Except String (Pair h c)
  named : {h c : Worker} → Pair h c → h.name = c.name

/-- A strategy can inspect the complete fast definition list to
    resolve a callee before validating its caller. -/
abbrev Family := List String → Strategy

inductive Workers (strategy : Strategy) : Option Worker → Option Worker → Prop where
  | absent : Workers strategy none none
  | present (link : strategy.Pair h c) : Workers strategy (some h) (some c)

private def check (strategy : Strategy) (originals : List String) (hot cold : Option Worker) : Except String (PLift (Workers strategy hot cold)) :=
  match hot,cold with
  | none,none => .ok ⟨.absent⟩
  | some h,some c => (strategy.validate h c originals).map (fun proof => ⟨.present proof⟩)
  | _,_ => .error "different worker coverage between target profiles"

theorem identical (strategy : Strategy) (w : Option Worker) : Workers strategy w w := by
  cases w with
  | none => exact .absent
  | some w => exact .present (strategy.plain w)

abbrev Compatible (hot cold : String) := hot = cold ∨ Foreign.Parser.read hot = none ∧ Foreign.Parser.read cold = none

theorem handlers (ok : Compatible h c) : Foreign.Parser.read h = Foreign.Parser.read c := by
  rcases ok with rfl | ⟨a,b⟩
  · rfl
  · exact a.trans b.symm

inductive Units (strategy : Strategy) : List String → List String → Prop where
  | empty : Units strategy [] []
  | more (body : Workers strategy (Parser.parseWorker h) (Parser.parseWorker c)) (same : Compatible h c)
      (tail : Units strategy hs cs) : Units strategy (h :: hs) (c :: cs)

private def compareWith (strategy : Strategy) (originals : List String) : (hs cs : List String) → Except String (PLift (Units strategy hs cs))
  | [],[] => .ok ⟨.empty⟩
  | h::hs,c::cs => do
    if eq : h = c then
      let tail ← compareWith strategy originals.tail hs cs
      return ⟨.more (eq ▸ identical strategy _) (.inl eq) tail.down⟩
    if plain : (Foreign.Parser.read h).isNone ∧ (Foreign.Parser.read c).isNone then
      let w ← check strategy originals.head?.toList (Parser.parseWorker h) (Parser.parseWorker c)
      let rest ← compareWith strategy originals.tail hs cs
      have e : Compatible h c := .inr ⟨Option.isNone_iff_eq_none.mp plain.1,Option.isNone_iff_eq_none.mp plain.2⟩
      return ⟨.more w.down e rest.down⟩
    throw "different foreign definitions between target profiles"
  | _,_ => .error "different numbers of definitions between target profiles"

def compare (strategy : Strategy) (hs cs : List String) (originals : List String := []) :=
  compareWith strategy originals hs cs

theorem reflexive (strategy : Strategy) (xs : List String) : Units strategy xs xs := by
  induction xs with
  | nil => exact .empty
  | cons _ _ ih => exact .more (identical strategy _) (.inl rfl) ih

end Vive.C.Scalar.Profiles
