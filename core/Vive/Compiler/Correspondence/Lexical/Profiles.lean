-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Admission
import Vive.Compiler.Correspondence.Lexical.Denials
import Vive.Compiler.Correspondence.Lexical.Hosted.Reply
import Vive.Compiler.Correspondence.Lexical.Encoding
import Vive.Compiler.Correspondence.Lexical.Borrowed.InputDomains
import Vive.Compiler.Correspondence.Lexical.ReturnSites
import Vive.Compiler.Correspondence.Regions.Interpretation

/-! A lexical call passes its input words in order and receives its
    result in the trailing slots. A caller uses an imported name,
    arity and result shape. Agreement relates each permitted response
    to an actual prepared call or a hypothesized recursive contract. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference Region.Reference

def callArgs (args : List UInt64) (width := 1) : Slots :=
  (args.map (fun x => some (Value.word x)) ++ List.replicate width none).toArray

abbrev start (q : CheckedProc) (args : List UInt64) (width := 1) := Machine.frame q (callArgs args width)

@[simp] theorem callArgs_words (ws : Packet) (k : Nat) :
    Borrowed.callArgs (ws.map Borrowed.Actual.word) k = callArgs ws k := by
  simp [Borrowed.callArgs,callArgs,Function.comp_def,Borrowed.Actual.encode]

structure Profile where
  symbol : String
  arity : Nat
  params : Borrowed.Formals
  result : Shape
  exits : Routes.Exits
  requires : Option Shape := none
  encoding : Encoding := .packet

def Profile.width (s : Profile) := s.encoding.width s.result

def Profile.accepts (sig : Profile) := Borrowed.admitted sig.requires

structure Imports where
  lookup : Request → Option Profile
  routes : Routes.Table := Routes.empty
  native : HostFrame.Table := HostFrame.empty
  region : Nat := 0
  tasks : Bool := false
  arbiter : Option String := none
  denials : Denials := []
  access : String → Access → Bool := fun _ _ => false

instance : CoeFun Imports (fun _ => Request → Option Profile) := ⟨Imports.lookup⟩

/-- Authority at a pending request. The descriptor and input contract
    hold at dispatch, before an internal or external reply arrives. -/
inductive Imports.Allows (imp : Imports) (roots : Roots) : Request → Packet → Prop where
  | call {sig : Profile} (picked : imp req = some sig)
      (given : sig.params.provide roots req args = some xs) (typed : sig.accepts xs) :
      imp.Allows roots req args
  | access (allowed : imp.access name kind) (bound : roots name = some d) : imp.Allows roots (.access name kind) args
  | launch : imp.Allows roots (.launch scope name) args
  | foreign {f : HostFrame} (picked : imp.native target = some f) (size : args.length = f.formals.length) :
      imp.Allows roots (.foreign f) args

def isolated : Imports := {lookup := fun _ => none}

structure Worker where
  proc : CheckedProc
  output : Nat
  result : Shape
  imports : Imports
  ports : Ports
  encoding : Encoding := .packet

def Worker.width (w : Worker) := w.encoding.width w.result

def Worker.outputs (w : Worker) := List.range' w.output w.width

abbrev Responses (σ : Type) := Region.Meaning Event (World σ)

structure Agreement (imports : Imports) (p : Checked) (policy : RunPolicy)
    (oracle : Provider.Oracle σ) (calls : Contract σ) (accepts : Responses σ) (roots := Roots.empty) : Prop where
  exits : ∀ {name sig args a ok slots z}, imports name = some sig →
    Invoked p oracle calls sig.symbol args a (.returned ok slots) z → sig.exits ok
  native : HostFrame.delegates imports.native p oracle accepts
  routes : Routes.Transparent imports.routes p policy oracle calls
  launch : imports.tasks → ∀ {g n v a b}, accepts ⟨.launch g n,[],v⟩ a b ↔ Launch.provider oracle imports.arbiter (imports.denials.allow policy g n) a v b
  controller : ∀ {key}, imports.arbiter = some key → Launch.selected p key
  access : ∀ {name op d args before after_ value}, imports.access name op → roots name = some d →
    (accepts ⟨.access name op,args,value⟩ before after_ ↔
      Access.apply op d before.1 args = (value,after_.1) ∧ after_.2 = before.2)
  runs : entails calls (actual p policy oracle)
  produce : ∀ {name sig args logical actuals a value b}, imports name = some sig →
    sig.params.provide roots name args = some logical → Borrowed.EquivalentArgs logical actuals → sig.accepts actuals →
    accepts ⟨name,args,value⟩ a b → ∃ slots,
      Invoked p oracle calls sig.symbol (Borrowed.callArgs actuals sig.width) a (.returned (sig.encoding.flag value) slots) b ∧
      sig.encoding.present sig.arity sig.result value slots ∧ Borrowed.returned actuals slots
  observe : ∀ {name sig args logical actuals a stop b}, imports name = some sig →
    sig.params.provide roots name args = some logical → Borrowed.EquivalentArgs logical actuals → sig.accepts actuals →
    Invoked p oracle calls sig.symbol (Borrowed.callArgs actuals sig.width) a stop b → ∃ value slots,
      accepts ⟨name,args,value⟩ a b ∧ stop = .returned (sig.encoding.flag value) slots ∧
      sig.encoding.present sig.arity sig.result value slots ∧ Borrowed.returned actuals slots

theorem Agreement.isolated : Agreement Lexical.isolated p policy oracle (actual p policy oracle) accepts where
  exits := fun h => by cases h
  native := HostFrame.no_calls
  routes := Routes.transparent_empty
  launch := fun h => by cases h
  controller := fun h => by cases h
  access := fun h => by cases h
  runs := fun r => r
  produce := fun h => by cases h
  observe := fun h => by cases h

end Vive.Compiler.Correspondence.Lexical
