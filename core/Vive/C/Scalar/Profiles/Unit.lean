-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Foreign.Program

/-! Compare each pair of definition texts selected by the same
    translation unit's two target profiles. -/
namespace Vive.C.Scalar.Profiles

structure Strategy where
  Pair : Worker → Worker → Type
  plain : (w : Worker) → Pair w w
  validate : (h c : Worker) → Except String (Pair h c)
  named : {h c : Worker} → Pair h c → h.name = c.name

inductive Workers (strategy : Strategy) : Option Worker → Option Worker → Prop where
  | absent : Workers strategy none none
  | present (link : strategy.Pair h c) : Workers strategy (some h) (some c)

private def check (strategy : Strategy) (hot cold : Option Worker) : Except String (PLift (Workers strategy hot cold)) :=
  match hot,cold with
  | none,none => .ok ⟨.absent⟩
  | some h,some c => (strategy.validate h c).map (fun proof => ⟨.present proof⟩)
  | _,_ => .error "different worker coverage between target profiles"

private theorem identical (strategy : Strategy) (w : Option Worker) : Workers strategy w w := by
  cases w with
  | none => exact .absent
  | some w => exact .present (strategy.plain w)

inductive Units (strategy : Strategy) : List String → List String → Prop where
  | empty : Units strategy [] []
  | more (body : Workers strategy (Parser.parseWorker h) (Parser.parseWorker c)) (same : Foreign.Parser.read h = Foreign.Parser.read c)
      (tail : Units strategy hs cs) : Units strategy (h :: hs) (c :: cs)

def compare (strategy : Strategy) : (hs cs : List String) → Except String (PLift (Units strategy hs cs))
  | [],[] => .ok ⟨.empty⟩
  | h::hs,c::cs => do
    if eq : h = c then
      let tail ← compare strategy hs cs
      return ⟨.more (eq ▸ identical strategy _) (congrArg _ eq) tail.down⟩
    if plain : (Foreign.Parser.read h).isNone ∧ (Foreign.Parser.read c).isNone then
      let w ← check strategy (Parser.parseWorker h) (Parser.parseWorker c)
      let rest ← compare strategy hs cs
      have e := (Option.isNone_iff_eq_none.mp plain.1).trans (Option.isNone_iff_eq_none.mp plain.2).symm
      return ⟨.more w.down e rest.down⟩
    throw "different foreign definitions between target profiles"
  | _,_ => .error "different numbers of definitions between target profiles"

theorem reflexive (strategy : Strategy) (xs : List String) : Units strategy xs xs := by
  induction xs with
  | nil => exact .empty
  | cons _ _ ih => exact .more (identical strategy _) rfl ih

end Vive.C.Scalar.Profiles
