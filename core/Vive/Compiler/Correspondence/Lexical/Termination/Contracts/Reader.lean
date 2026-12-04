-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Scan
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Window
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Prefix

/-! Check all callee obligations against resolved lexical declarations.
    Candidate contracts are proposed from the packet arity. Each
    contract used by a caller is proved for the particular supplied
    declaration, for all its input words, grants and external results. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Contracts
abbrev Lookup (p : Borrowed.Program) := (k : String) → Option (PLift (Settled p k))

private def across {P : String → Prop} (d : Borrowed.Definition) (f : (k : String) → Option (PLift (P k)))
    (names : List String) : Option (PLift (Covered (fun n => ∀ k, d.resolve n = some k → P k) names)) :=
  if h : ∀ n ∈ names, (d.resolve n).all (fun k => (f k).isSome) then
    some ⟨by
      intro n hit k eq
      have yes := h n hit
      rw [eq] at yes
      exact ((f k).get yes).down⟩
  else none

private def plain {p : Borrowed.Program} (lookup : Lookup p) (key : String)
    (propose : (first body : Scalar) → Option (Cycle size (fun _ => True) first body post)) :
    Option (PLift (Valid p key post)) := do
  match h : p key with
  | none => none
  | some d =>
    let s ← Script.read d.decl.body size
    let proof ← propose s.first s.body
    let children ← across d lookup s.names
    return ⟨s.simple h proof children.down⟩

private def services (f : Services) (d : Borrowed.Definition) : Services :=
  fun n => f ((d.resolve n).getD "")

private def using_ {p : Borrowed.Program} (key : String) (f : Services)
    (provide : (k : String) → Option (PLift (Valid p k (f k).spec)))
    (propose : (svc : Services) → (first body : Scalar) → Option (Cycle size (law svc) first body post)) :
    Option (PLift (Valid p key post)) := do
  match h : p key with
  | none => none
  | some d =>
    let s ← Script.read d.decl.body size
    let proof ← propose (services f d) s.first s.body
    let children ← across d provide s.names
    return ⟨s.valid h proof (by
      intro name member k k'
      simp only [services,k',Option.getD_some]
      exact children.down name member k k')⟩

private def arity (p : Borrowed.Program) (k : String) : Option Nat := do
  let d ← p k
  let (_,t) ← d.decl.body.params.head?
  return t.width

private def profile (p : Borrowed.Program) (k : String) :=
  if arity p k = some 3 then restores true else Consumption.service

private def suppliers {p : Borrowed.Program} (lookup : Lookup p) (key : String) :
    Option (PLift (Valid p key (profile p key).spec)) :=
  if h : arity p key = some 3 then do
    let proof ← plain lookup key Prefix.check
    return ⟨by rw [profile,if_pos h]; exact proof.down⟩
  else do
    let proof ← using_ key (fun _ => restores false) (fun k => plain lookup k echo?) Window.check
    return ⟨by rw [profile,if_neg h]; exact proof.down⟩

def check {p : Borrowed.Program} (lookup : Lookup p) (key : String) : Option (PLift (Settled p key)) := do
  if arity p key = some 0 then
    let h ← using_ key (profile p) (suppliers lookup) Scan.check
    return ⟨Valid.settled h.down⟩
  let h ← suppliers lookup key
  return ⟨Valid.settled h.down⟩

end Contracts

end Termination

end Vive.Compiler.Correspondence.Lexical
