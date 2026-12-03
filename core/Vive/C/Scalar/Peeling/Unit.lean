-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Peeling.Worker
import Vive.C.Scalar.Foreign.Program

/-! Compare each pair of definition texts selected by the same
    translation unit's two target profiles. -/
namespace Vive.C.Scalar.Peeling

inductive Workers : Option Worker → Option Worker → Prop where
  | absent : Workers none none
  | present (link : Pair h c) : Workers (some h) (some c)

private def check (hot cold : Option Worker) : Except String (PLift (Workers hot cold)) :=
  match hot,cold with
  | none,none => .ok ⟨.absent⟩
  | some h,some c => (validate h c).map (fun proof => ⟨.present proof⟩)
  | _,_ => .error "different worker coverage between target profiles"

private theorem identical (w : Option Worker) : Workers w w := by
  cases w with
  | none => exact .absent
  | some w => exact .present (plain w)

inductive Units : List String → List String → Prop where
  | empty : Units [] []
  | more (body : Workers (Parser.parseWorker h) (Parser.parseWorker c)) (same : Foreign.Parser.read h = Foreign.Parser.read c)
      (tail : Units hs cs) : Units (h :: hs) (c :: cs)

def compare : (hs cs : List String) → Except String (PLift (Units hs cs))
  | [],[] => .ok ⟨.empty⟩
  | h::hs,c::cs => do
    if eq : h = c then
      let tail ← compare hs cs
      return ⟨.more (eq ▸ identical _) (congrArg _ eq) tail.down⟩
    if plain : (Foreign.Parser.read h).isNone ∧ (Foreign.Parser.read c).isNone then
      let w ← check (Parser.parseWorker h) (Parser.parseWorker c)
      let rest ← compare hs cs
      have e := (Option.isNone_iff_eq_none.mp plain.1).trans (Option.isNone_iff_eq_none.mp plain.2).symm
      return ⟨.more w.down e rest.down⟩
    throw "different foreign definitions between target profiles"
  | _,_ => .error "different numbers of definitions between target profiles"

end Vive.C.Scalar.Peeling
