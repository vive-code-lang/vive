-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Segments.Order
import Vive.Compiler.Correspondence.Lexical.Termination.Symbolic.Profiles

/-! Check a proposed relation on the live operands of each labelled
    transfer. The symbolic result retains the tests on its path and
    the packet positions whose values are expressions in the input. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Segments
open Symbolic

abbrev Branch := Conditions × PacketForm
abbrev Rule := Inputs → Nat → Inputs → Prop
abbrev Step := Inputs → Inputs → Prop

def Confirm (b : Branch) (p : Rule) :=
  ∀ {v t ys j}, Holds v b.1 → PacketForm.Fits v b.2 (t::ys) → t.toNat = j+1 → p v j (lane ys)

def Relation (b : Branch) (p : Step) := ∀ {v t ys}, Holds v b.1 → PacketForm.Fits v b.2 (t::ys) → p v (lane ys)

def Inspects (p : Rule) := (c : Branch) → Option (PLift (Confirm c p))

def Passes (p : Rule) (expr : Scalar) (key : Binding) :=
  ∀ {s i ws}, Jump expr s i ws → p (lane (fetch s key)) i (lane ws)

def examine (inspect : Inspects p) (e : Scalar) (key : Binding) (width : Nat) : Option (PLift (Passes p e key)) :=
  if verified : ∀ c ∈ outcomes e key width, (inspect c).isSome then
    some ⟨by
      rintro s i args ⟨tag,_,go,eq⟩
      obtain ⟨cs,form,matched,ok,fits⟩ := observed go key width
      exact ((inspect (cs,form)).get (verified _ matched)).down ok fits eq⟩
  else none

abbrev Start (p : Nat → Inputs → Prop) (e : Scalar) := ∀ {s i ws}, Jump e s i ws → p i (lane ws)

def initial? (inspect : Inspects (fun _ => p)) (key : Binding) (e : Scalar) : Option (PLift (Start p e)) :=
  match examine inspect e key 1 with
  | some h => some ⟨fun jump => h.down jump⟩
  | none =>
    match e with
    | .withVar k _ body => do
      let ok ← initial? inspect k body
      return ⟨by
        rintro s i ws ⟨tag,_,go,eq⟩
        rw [Scalar.value] at go
        obtain ⟨_,_,_,_,tail,_⟩ := (Computation.run_thenSome ..).mp go
        exact ok.down ⟨tag,_,tail,eq⟩⟩
    | _ => none

def tagged (b : Branch) := (b.2.cell 0).bind Term.literal?

theorem reads {b : Branch} (tag : tagged b = some t) (fit : PacketForm.Fits v b.2 (x::xs)) : x = t := by
  unfold tagged at tag
  cases cell : b.2.cell 0 <;> simp only [cell,Option.bind_none,Option.bind_some] at tag
  · cases tag
  · exact (Option.some.inj (fit.value cell)).trans (Term.read_literal tag)

def returned (b : Branch) (i : Nat) := b.2.cell (i+1)

theorem word {b : Branch} (hit : returned b i = some a) (fit : PacketForm.Fits v b.2 (x::xs)) : lane xs i = a.eval v := by
  have chosen := fit.value hit
  change xs[i]? = _ at chosen
  rw [lane,chosen]; rfl

def live : Binding := .named "live"

theorem supplied (xs : Packet) : fetch (Labels.scope xs) live = xs := by simp [fetch,live,Labels.scope,List.lookup]

end Segments

end Termination

end Vive.Compiler.Correspondence.Lexical
