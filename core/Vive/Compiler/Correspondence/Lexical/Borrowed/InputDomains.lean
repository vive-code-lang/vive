-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.EmptyViews
import Vive.Compiler.Correspondence.Lexical.Rows

/-! A procedure may require its caller to supply values in the declared
    input shapes. Borrowed descriptors occupy separate positions.
    Project the value lanes from a call after consuming each loan's
    optional interval endpoints. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Borrowed

def packet : Actuals → Packet
  | [] => []
  | .word x::xs => x::packet xs
  | .view _::xs => packet xs

theorem Given.packet (h : Given env fs xs words) : Borrowed.packet xs = words := by
  induction h <;> simp_all [Borrowed.packet]

theorem EquivalentArgs.packet (h : EquivalentArgs xs ys) : Borrowed.packet xs = Borrowed.packet ys := by
  induction h <;> simp_all [Borrowed.packet]

def admitted (requires : Option Shape) (args : Actuals) := ∀ d ∈ requires, d.contains (packet args)

@[simp] theorem allowed : admitted none args := by simp [admitted]

theorem admitted.transport (h : admitted d a) (same : EquivalentArgs a b) : admitted d b := by
  simpa only [admitted,same.packet] using h

def Declaration.inputs (d : Declaration) := Shape.fields (d.body.params.map Prod.snd)

def Declaration.requires (d : Declaration) (known : Bool) :=
  if known then some d.inputs else none

def Declaration.accepts (d : Declaration) (args : Actuals) := d.inputs.contains (packet args)

theorem Declaration.accepts_iff {d : Declaration} : admitted (d.requires true) args ↔ Declaration.accepts d args := by
  simp [admitted,Declaration.requires,accepts]

private theorem parameters_cons (n : String) (d : Shape) (fs : Named Shape) (xs : Packet) :
    (parameters ((n,d)::fs) xs).isSome ↔ d.contains (xs.take d.width) ∧ (parameters fs (xs.drop d.width)).isSome := by
  simp only [parameters]; split <;> simp_all

theorem inputs_iff (fs : Named Shape) (xs : Packet) :
    (Shape.fields (fs.map Prod.snd)).contains xs ↔ (parameters fs xs).isSome := by
  induction fs generalizing xs with
  | nil => cases xs <;> simp [Shape.fields,parameters]
  | cons f fs ih =>
    rcases f with ⟨n,d⟩
    rw [List.map_cons,Shape.fields,Shape.product_iff,parameters_cons,←ih]
    constructor
    · rintro ⟨a,b,rfl,head,tail⟩
      have count := Shape.size head
      rw [←count]
      simpa using And.intro head tail
    · rintro ⟨head,tail⟩
      exact ⟨_,_,(List.take_append_drop ..).symm,head,tail⟩

theorem Declaration.bound_iff (d : Declaration) : d.accepts args ↔ (parameters d.body.params (packet args)).isSome :=
  inputs_iff ..

private def words : Formals → List Loan → Packet α → Packet α
  | .word::ps,ls,x::xs => x::words ps ls xs
  | .view .. :: ps,l::ls,xs => words ps ls (xs.drop (if l.window then 2 else 0))
  | _,_,_ => []

private theorem words_map (f : α → β) (ps : Formals) (ls : List Loan) (args : Packet α) :
    (words ps ls args).map f = words ps ls (args.map f) := by
  induction ps generalizing ls args with
  | nil => rfl
  | cons k fs ih =>
    cases k with
    | word => cases args <;> simp [words,ih]
    | view => cases ls <;> simp [words,ih]

private theorem rest {p : Loan} (h : p.take env xs = some (b,ys)) : xs.drop (if p.window then 2 else 0) = ys := by
  cases seen : env p.name with
  | none => simp [Loan.take,seen] at h
  | some view =>
    cases mode : p.window with
    | false =>
      simp [Loan.take,seen,mode] at h
      exact h.2
    | true =>
      rcases xs with _|⟨lo,_|⟨hi,ws⟩⟩ <;> simp [Loan.take,seen,mode] at h
      cases sel : view.slice lo.toNat (hi.toNat-lo.toNat) <;> simp [sel] at h
      exact h.2.2

theorem packet_of_supply {fs : Formals} (h : fs.supply env loans args = some xs) : packet xs = words fs loans args := by
  induction fs generalizing args loans xs with
  | nil => cases loans <;> cases args <;> cases h; rfl
  | cons p ps ih =>
    cases p with
    | word =>
      cases args with
      | nil => cases loans <;> cases h
      | cons a bs =>
        obtain ⟨_,tail,rfl⟩ := Option.map_eq_some'.mp h
        simp [words,packet,ih tail]
    | view =>
      cases loans with
      | nil => cases args <;> cases h
      | cons q ls =>
        cases obs : q.take env args <;> simp [Formals.supply,obs] at h
        rename_i v
        rcases v with ⟨b,ys⟩
        cases sub : Formals.supply env ps ls ys <;> simp [sub] at h
        cases h.2
        simpa only [packet,words,rest obs] using ih sub

def validateInput (f : Facts) (requires : Option Shape) (fs : Formals) (req : Request) (ts : Terms) :
    Core.Result (PLift (∀ {v ctx xs}, f.holds v → fs.provide ctx req (ts.eval v) = some xs → admitted requires xs)) := do
  match requires with
  | none => return ⟨fun _ _ => allowed⟩
  | some ty =>
    match req with
    | .procedure name loans =>
      let some ⟨true,accept⟩ := ty.admits? f (words fs loans ts) | throw s!"unproved input domain for '{name}'"
      return ⟨fun {v} _ _ h supply d eq => by
        cases Option.some.inj eq
        rw [packet_of_supply supply]
        simpa only [Terms.eval,words_map] using (accept v h).mpr rfl⟩
    | _ => throw "expected a source procedure"

end Borrowed

end Vive.Compiler.Correspondence.Lexical
