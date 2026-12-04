-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Propagation.Opaque
import ViveProofs.Ownership.Termination.Models.Ordinary
import Vive.Core.Reference.Library.UTF8.Window.Reader

/-!
# Progress across a supplied UTF-8 window

The checked packed-window implementation accepts any
word of bytes. When the requested room fits in a single
window, a successful return consumes exactly that room.
A caller can therefore advance its cursor even while the
bytes themselves remain unknown to the analysis.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

namespace Window
open Library.UTF8

def wordLike : Fact → Bool | .wordAny | .word _ => true | _ => false
def empty_ : Fact → Bool | .vacant => true | _ => false

theorem validWord (p : Holds f x) (h : wordLike f) : ∃ w, x = some (.word w) := by
  cases p <;> try contradiction
  all_goals exact ⟨_,rfl⟩

theorem vacant (p : Holds f x) (h : empty_ f) : x = none := by cases p <;> first | contradiction | rfl

structure Ready (s : Store) (n : UInt64) : Prop where
  size : s.size = 4
  bits : wordLike s[0]!
  amount : s[1]! = .word n
  used : empty_ s[2]!
  error : empty_ s[3]!
  limit : n.toNat ≤ 8

theorem Ready.args (ready : Ready s n) (fit : Fits s t) :
    ∃ bits, t = #[some (.word bits),some (.word n),none,none] := by
  obtain ⟨x,h0⟩ := validWord (fit.at_ 0) ready.bits
  have h : Holds (.word n) t[1]! := ready.amount ▸ fit.at_ 1
  have h1 : t[1]! = some (.word n) := by generalize t[1]! = v at *; cases h; rfl
  have h2 := vacant (fit.at_ 2) ready.used
  have h3 := vacant (fit.at_ 3) ready.error
  refine ⟨x,Array.ext (fit.size.symm.trans ready.size) ?_⟩
  intro i a b
  have range : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by have := ready.size; have := fit.size; omega
  rcases range with rfl | rfl | rfl | rfl <;> rw [← getElem!_pos t _ a] <;> assumption

theorem used (p : Library.UTF8.Window.Packet) (n : p.room.toNat ≤ 8) (ok : validated p.result) :
    p.result.used.toUInt64 = p.room := by
  have eq : p.result = scan (Library.Bytes.Lanes.bytes p.bits) p.room.toNat := by
    unfold Library.UTF8.Window.Packet.result chunk bounded limit
    simp [Nat.min_eq_left n]
  have clean := Library.UTF8.success.mp (Option.isNone_iff_eq_none.mp (show (scan _ _).error.isNone from eq ▸ ok))
  simp [eq,clean.valid,Library.UTF8.valid]

def marked (width : Nat) (n : UInt64) := Array.ofFn fun i : Fin width => if i.val = 2 then Fact.word n else .any

theorem mark (h : t[2]! = some (.word n)) : Fits (marked (t : Slots).size n) t := by
  apply Fits.of_each (by simp [marked])
  intro i bound
  rw [getElem!_pos (marked t.size n) i bound]
  simp only [marked,Array.getElem_ofFn]
  by_cases eq : i = 2
  · subst i; simp [h]; exact .word
  · rw [if_neg eq]; exact .any

theorem length (run : Leaves g q b out pc s) : out.size = s.size := by
  induction run with
  | here => rfl
  | step turn _ ih => exact ih.trans (sizeOfTurn turn)

def summary (ok : Ready s n) (found : Machine.findProc g name = .ok q) (local_ : q.decl.nativeLeaf = none)
    (checked : Library.UTF8.Window.Worker g q) : Invocation g name s :=
  let width := 4 + q.decl.locals.length
  ⟨[(true,marked width n),(false,Array.replicate width .any)],by
    intro t h σ policy oracle mem host
    rintro ⟨_,site,_,div⟩
    cases Except.ok.inj (site.symm.trans found)
    obtain ⟨bits,rfl⟩ := ok.args h
    obtain ⟨_,ran,_⟩ := checked.executes ⟨bits,n,mem,policy⟩
    exact Models.ordinary ran div,by
    intro t b out h rep
    cases rep with
    | native site leaf => cases Except.ok.inj (site.symm.trans found); rw [local_] at leaf; contradiction
    | @worker _ policy _ _ mem _ _ _ site _ run =>
      cases Except.ok.inj (site.symm.trans found)
      have sz : out.size = width := by simpa [width,entrySlots,←h.size,ok.size] using length (leaves run)
      cases b
      · exact ⟨Array.replicate width .any,by simp,by rw [←sz]; exact Fits.unknown out⟩
      · obtain ⟨bits,rfl⟩ := ok.args h
        let p : Library.UTF8.Window.Packet := ⟨bits,n,mem,policy⟩
        obtain ⟨a,ran,seen⟩ := checked.executes p
        have result := (Models.deterministic ran run).1
        have yes : validated p.result = true := (Machine.Stop.returned.inj result).1.symm
        have same : out = a := (Machine.Stop.returned.inj result).2
        have consumed : out[2]! = some (.word n) := by
          rw [same,seen.read 2 (by simp [Library.UTF8.Window.spec,Library.UTF8.Window.output])]
          change some (Value.word p.result.used.toUInt64) = some (Value.word n)
          rw [used p ok.limit yes]
        exact ⟨marked width n,by simp,by rw [←sz]; exact mark consumed⟩⟩

def read (g : Checked) (name : String) (s : Store) : Option (Invocation g name s) := do
  let ⟨Fact.word n,prop⟩ ← (s[1]?).attach | none
  if h : s.size = 4 ∧ wordLike s[0]! ∧ empty_ s[2]! ∧ empty_ s[3]! ∧ n.toNat ≤ 8 then
    match found : Machine.findProc g name with
    | .error _ => none
    | .ok q =>
      if local_ : q.decl.nativeLeaf.isNone then
        let worker ← Library.UTF8.Window.raw? g q
        have amount : s[1]! = Fact.word n := by
          change s[1]? = some (Fact.word n) at prop
          rw [getElem!_def,prop]
        let ready : Ready s n := ⟨h.1,h.2.1,amount,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
        return summary ready found (Option.isNone_iff_eq_none.mp local_) worker
      none
  none

end Window

end ViveProofs.Ownership.Termination.Propagation
