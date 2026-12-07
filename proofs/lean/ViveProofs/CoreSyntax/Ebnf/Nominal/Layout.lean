-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Nominal.Words

/-! Layout attributes occupy complete words in declaration order.
    C allocator symbols are validated at Core declaration checking. -/
namespace ViveProofs.CoreSyntax.Ebnf.Nominal
open Grammar.Rule (ref)
open Physical.Nominal (Aligned Attributes reprC writeMark)
open Vive.Core.Foreign (isCSymbol)
open Vive.Source (RecordMembers)

def Symbols (s : Option (String × String)) := ∀ a b, s = some (a,b) → isCSymbol a ∧ isCSymbol b

def Disposer (s : Option String) := s.all isCSymbol = true

private theorem dispose (ok : Disposer s) :
    Written g (.optional disposal) (writeMark Physical.Nominal.disposal s) := by
  cases s with
  | none => exact Written.absent
  | some fn => exact ((Written.lit "dispose").seq ((Written.lit "c").seq (Written.symbol ok))).present

private theorem peerName {words rest : List String} (h : Physical.Nominal.Peer words peer rest) :
    Written g (.optional extensionFile) (writeMark Physical.Nominal.peerWords peer) := by
  cases h with
  | plain => exact Written.absent
  | @permit file rest valid =>
    have ok : Written g (.token "PATH") [file] := by
      apply Written.ofWords
      apply token_iff.mpr
      refine ⟨file,rfl,?_⟩
      simp only [vocabulary]
      have suffix : file.endsWith ".vive" := (Bool.and_eq_true_iff.mp valid).1
      simp [suffix]
    exact ((Written.lit "open").seq ((Written.lit "in").seq ok)).present

def layout (m : RecordMembers) :=
  writeMark Physical.Nominal.peerWords m.peer ++ (reprC m.reprC ++ (writeMark Physical.Nominal.alignment m.alignment ++
    (writeMark Physical.Nominal.allocation m.allocator ++ writeMark Physical.Nominal.disposal m.disposer)))

private theorem represent (flag : Bool) : Written g (.optional representation) (reprC flag) := by
  cases flag
  · exact Written.absent
  · exact ((Written.lit "repr").seq (Written.lit "C")).present

private theorem align (ok : Option.Rel Aligned text n) :
    Written g (.optional alignment) (writeMark Physical.Nominal.alignment text) := by
  cases ok with
  | none => exact Written.absent
  | some h => exact ((Written.lit "align").seq (Written.num h.1)).present

private theorem alloc (ok : Symbols s) :
    Written g (.optional allocation) (writeMark Physical.Nominal.allocation s) := by
  cases s with
  | none => exact Written.absent
  | some p =>
    obtain ⟨a,b⟩ := ok p.1 p.2 rfl
    have pair := (Written.symbol (g := g) a).seq (Written.symbol b)
    exact ((Written.lit "allocator").seq ((Written.lit "c").seq pair)).present

theorem Rules.attributes (r : Rules g) (member : Physical.Nominal.Members words m) (a : Attributes scope raw m attr) (ok : Symbols m.allocator) (drop : Disposer m.disposer) :
    Written g (ref "record-layout") (layout m) := by
  obtain ⟨_,_,_,_,_,_,peer,_⟩ := member
  exact ((peerName peer).seq ((represent _).seq ((align a.aligned).seq ((alloc ok).seq (dispose drop))))).grant (r.forms _ attrs (by simp [shapes]))

theorem noLayout (a : Attributes scope raw m attr) (flag : raw.isHostView ∨ raw.isHostOwned ∨ raw.isVariant) :
    layout m = [] := by
  obtain ⟨r,n,c,d⟩ := a.allowed flag
  have noPeer : m.peer = none := by
    cases h : m.peer with
    | none => rfl
    | some name =>
      have permit := a.peer (by simp [h])
      rcases flag with f | f | f <;> simp_all
  simp [layout,r,n,c,d,noPeer,reprC,writeMark]

end ViveProofs.CoreSyntax.Ebnf.Nominal
