-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Admission
import Vive.Compiler.Correspondence.Lexical.Denials
import Vive.Compiler.Correspondence.Lexical.Hosted.Reply
import Vive.Compiler.Correspondence.Lexical.Encoding
import Vive.Compiler.Correspondence.Lexical.Borrowed.InputDomains
import Vive.Compiler.Correspondence.Lexical.ReturnSites
import Vive.Compiler.Correspondence.Lexical.SmallStep.Signals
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

/-- Relate notices of pending requests before either side supplies an
    answer. A transparent adapter may contain the matching invocation. -/
structure Listening (imports : Imports) (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (calls : Contract σ) (roots : Roots) (probe : SmallStep.Probe σ) : Prop where
  clear : ∀ f w, probe.defect f w → SmallStep.disabled p policy f w
  call : ∀ {name sig args logical actuals a}, imports name = some sig →
    sig.params.provide roots name args = some logical → Borrowed.EquivalentArgs logical actuals → sig.accepts actuals →
    (probe.wanted name args a ↔ probe.raised sig.symbol (Borrowed.callArgs actuals sig.width) a)
  native : ∀ {key f args w}, imports.native key = some f →
    (probe.wanted (.foreign f) args w ↔ probe.raised key (HostFrame.initial f.formals args) w)
  launch : ∀ g n w, probe.wanted (.launch g n) [] w ↔ probe.gate imports.arbiter w
  access : ∀ n k args w, ¬probe.wanted (.access n k) args w
  routes : ∀ {name worker}, imports.routes name = some worker → ∀ {args w},
    probe.raised name args w ↔ ∃ i, SmallStep.Detects (activation p policy oracle calls) probe.focus.location i
      (.next (Machine.frame worker args) [] w.1,w.2)

theorem Listening.quiet (a : Listening imports p policy oracle calls roots probe)
    (h : Machine.advance p policy f [] mem = .ok z) (local_ : depth z = 0) :
    ¬probe.focus.location (.next f [] mem,state) :=
  SmallStep.unflagged a.clear h local_

theorem Listening.none : Listening imports p policy oracle calls roots {} where
  clear := by intros; contradiction
  call := by intros; rfl
  native := by intros; rfl
  launch := by simp [SmallStep.Probe.gate]
  access := by intros; exact id
  routes := by
    intro _ _ _ _ _
    constructor
    · exact False.elim
    · rintro ⟨_,_,y,_,hit,_⟩
      exact SmallStep.silent y hit

structure Agreement (imports : Imports) (p : Checked) (policy : RunPolicy)
    (oracle : Provider.Oracle σ) (calls : Contract σ) (accepts : Responses σ) (roots := Roots.empty) (probe : SmallStep.Probe σ := {}) : Prop where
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
  signals : Listening imports p policy oracle calls roots probe

theorem Agreement.listen (a : Agreement imports p policy oracle calls reply roots)
    (signal : Listening imports p policy oracle calls roots probe) : Agreement imports p policy oracle calls reply roots probe :=
  {a with signals := signal}

theorem Agreement.isolated : Agreement Lexical.isolated p policy oracle (actual p policy oracle) accepts where
  signals := Listening.none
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
