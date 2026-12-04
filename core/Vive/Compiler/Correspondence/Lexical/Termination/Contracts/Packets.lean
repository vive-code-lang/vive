-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Values

/-! Validate packet assertions along every symbolic branch of a
    contract-aware expression. A prefix can leave selected words
    unconstrained while naming the values needed by the next phase. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Contracts
open Symbolic
open PacketForm

abbrev Form := PacketForm

def fields (ts : List (Option Term)) (rest := PacketForm.nil) : Form := ts.foldr PacketForm.cons rest


def x (i : Nat) := some (Term.input i)
def num (k : UInt64) := some (Term.lit k)

def covers : Form → Form → Bool
  | _,.any | .nil,.nil => true
  | .cons a xs,.cons b ys => (b.isNone || a == b) && covers xs ys
  | _,_ => false

theorem project (ok : PacketForm.Fits v f ws) (proof : covers f target) : PacketForm.Fits v target ws := by
  induction ok generalizing target <;> cases target <;> simp [covers] at proof <;> try exact .any
  case nil.nil => exact .nil
  case cons.cons a b ih t tail =>
    refine .cons ?_ (ih proof.2)
    rcases proof.1 with rfl|rfl <;> first | assumption | exact Symbolic.Word.any

def instantiate (v : Lexical.Inputs) : Form → Packet → Packet
  | .nil, _ => []
  | .any, ws => ws
  | .cons t p, ws => (t.map (·.eval v) |>.getD (ws.headD 0)) :: instantiate v p ws.tail

theorem shaped (ok : PacketForm.Fits v f ws) : ws = instantiate v f ws := by
  induction ok with
  | nil | any => rfl
  | @cons t a _ _ h _ ih =>
    cases t with
    | none => exact congrArg (a :: ·) ih
    | some t => exact Eq.trans (congrArg (· :: _) (h rfl).symm) (congrArg (_ :: ·) ih)

abbrev Fact := Lexical.Inputs → Packet → Prop
abbrev Case := Conditions × Form

def Verifies (prop : Fact) (c : Case) := ∀ {v ws}, Holds v c.1 → PacketForm.Fits v c.2 ws → prop v ws

abbrev Certificate (p : Fact) := (c : Case) → Option (PLift (Verifies p c))

def Validated (law : Law) (form : Form) (e : Scalar) (P : Fact) :=
  ∀ {v args tr out}, PacketForm.Fits v form args → (e.value (Labels.scope args)).Run tr (some out) → Checked law tr → P v out

private theorem initial (h : PacketForm.Fits v shape_ ws) :
    Symbolic.Fits v (input (.named "live") shape_) (Labels.scope ws) := Symbolic.Fits.empty.add h

def validate (svc : Services) (shape : Form) (e : Scalar) (check : Certificate P) :
    Option (PLift (Validated (law svc) shape e P)) :=
  let found := infer svc (input (.named "live") shape) e
  if verified : ∀ c ∈ found.cases_, (check c).isSome then
    some ⟨by
      intro v args tr out h run ok
      obtain ⟨cs,p,hit,conditions,frame⟩ := found.checked (initial h) run ok
      exact ((check (cs,p)).get (verified _ hit)).down conditions frame⟩
  else none

def free (_ : String) := unrestricted

theorem free_log : Checked (law free) t := by
  intro e _
  cases e with
  | mk req args ans =>
    cases req <;> try exact True.intro
    cases ans <;> exact fun _ => True.intro

def certify (shape : Form) (e : Scalar) (check : Certificate P) :
    Option (PLift (Validated (fun _ => True) shape e P)) := do
  let h ← validate free shape e check
  return ⟨fun ok run _ => h.down ok run free_log⟩

theorem two {args : Packet} (size : args.length = 2) : ∃ a b, args=[a,b] := by
  rcases args with _|⟨a,_|⟨b,_|t⟩⟩ <;> simp_all

theorem three {args : Packet} (size : args.length = 3) : ∃ a b c, args=[a,b,c] := by
  cases args with
  | nil => contradiction
  | cons x tail =>
    obtain ⟨y,z,rfl⟩ := two (args := tail) (by simpa using size)
    exact ⟨x,y,z,rfl⟩

end Contracts

end Termination

end Vive.Compiler.Correspondence.Lexical
