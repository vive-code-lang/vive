-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Joining
import Vive.Core.Reference.Provider.Call

namespace Vive.Compiler.Correspondence.Lexical
open Vive.Core Reference

namespace Launch

/-- A decision may update the host state at a lexical launch.
    Ordinary policy grants make no state transition. -/
abbrev Relation (ω : Type) := Bool → ω → Option Packet → ω → Prop

def direct : Relation ω := fun b x v y => v = Task.answer b ∧ y = x

/-- The status of the designated provider supplies the grant.
    The operation has no operands. Its effect determines the
    memory and host state at the next source command. -/
def provider (oracle : Provider.Oracle σ) (symbol : Option String) : Relation (Memory × σ) :=
  match symbol with
  | none => direct
  | some name => fun _ x v y => ∃ out, oracle (.external name) #[] x.1 x.2 out y.2 ∧
      v = Task.answer out.ok ∧ y.1 = out.mem

def selected (p : Checked) (symbol : String) :=
  ∃ q, Machine.findProc p symbol = .ok q ∧ q.decl.nativeLeaf = some (.external symbol)

def supplies (p : Checked) (symbol : Option String) (other : Prop) :=
  match symbol with
  | none => other
  | some key => selected p key ∧ other

theorem supplies.offers (h : supplies p symbol other) (yes : symbol = some key) : selected p key := by cases yes; exact h.1

theorem supplies.rest (h : supplies p symbol other) : other := by cases symbol <;> first | exact h | exact h.2

def Responsive (oracle : Provider.Oracle σ) (symbol : Option String) :=
  ∀ key, symbol = some key → ∀ m h, ∃ out last, oracle (.external key) #[] m h out last

theorem Responsive.direct_ : Responsive oracle none := fun _ h => by cases h

theorem Responsive.answer {oracle : Provider.Oracle σ} (h : Responsive oracle symbol) (w : Memory × σ) (b : Bool) :
    ∃ v t, provider oracle symbol b w v t := by
  cases symbol with
  | none => exact ⟨_,_,rfl,rfl⟩
  | some key =>
    obtain ⟨out,next,sent⟩ := h key rfl w.1 w.2
    exact ⟨_,(out.mem,next),out,sent,rfl,rfl⟩

end Launch

end Vive.Compiler.Correspondence.Lexical
