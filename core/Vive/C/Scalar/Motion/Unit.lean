-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Worker

/-! Compare each pair of definition texts selected by the same
    translation unit's two target profiles. -/
namespace Vive.C.Scalar.Motion

inductive Workers (offer : Providers) : Option Worker → Option Worker → Prop where
  | absent : Workers offer none none
  | present (link : Pair h c offer) : Workers offer (some h) (some c)

private def check (offer : Providers) (hot cold : Option Worker) : Except String (PLift (Workers offer hot cold)) :=
  match hot,cold with
  | none,none => .ok ⟨.absent⟩
  | some h,some c => (validate h c offer).map (fun proof => ⟨.present proof⟩)
  | _,_ => .error "different worker coverage between target profiles"

theorem identical (offer : Providers) (w : Option Worker) : Workers offer w w := by
  cases w with
  | none => exact .absent
  | some w => exact .present (plain w offer)

abbrev Compatible (hot cold : String) := hot = cold ∨ Foreign.Parser.read hot = none ∧ Foreign.Parser.read cold = none

theorem handlers (ok : Compatible h c) : Foreign.Parser.read h = Foreign.Parser.read c := by
  rcases ok with rfl | ⟨a,b⟩
  · rfl
  · exact a.trans b.symm

inductive Definitions (offer : Providers) : List String → List String → Prop where
  | empty : Definitions offer [] []
  | more (body : Workers offer (Parser.parseWorker h) (Parser.parseWorker c)) (same : Compatible h c)
      (tail : Definitions offer hs cs) : Definitions offer (h :: hs) (c :: cs)

private def compareWith (offer : Providers) : (hs cs : List String) → Except String (PLift (Definitions offer hs cs))
  | [],[] => .ok ⟨.empty⟩
  | h::hs,c::cs => do
    if eq : h = c then
      let tail ← compareWith offer hs cs
      return ⟨.more (eq ▸ identical offer _) (.inl eq) tail.down⟩
    if plain : (Foreign.Parser.read h).isNone ∧ (Foreign.Parser.read c).isNone then
      let w ← check offer (Parser.parseWorker h) (Parser.parseWorker c)
      let rest ← compareWith offer hs cs
      have e : Compatible h c := .inr ⟨Option.isNone_iff_eq_none.mp plain.1,Option.isNone_iff_eq_none.mp plain.2⟩
      return ⟨.more w.down e rest.down⟩
    throw "different foreign definitions between target profiles"
  | _,_ => .error "different numbers of definitions between target profiles"

theorem reflexive (offer : Providers) (xs : List String) : Definitions offer xs xs := by
  induction xs with
  | nil => exact .empty
  | cons _ _ ih => exact .more (identical offer _) (.inl rfl) ih

abbrev Units (hs cs : List String) := Definitions (providers hs) hs cs

def compare (hs cs : List String) : Except String (PLift (Units hs cs)) :=
  compareWith (providers hs) hs cs

end Vive.C.Scalar.Motion
