import Vive.Standard
import Vive.LinkFrontend

/-! Every source program elaborates against the same linked rules. Imports
resolve library names; procedure signatures describe the capabilities held. -/
namespace Vive.StandardFrontend

open Vive.Language
open Vive.Frontend
open Vive.Standard (Ctx Op Cut Local Event)

private def markers (imports : List Library) (words : List String) : Result (List String × Option String × Option String) := do
  let extract := fun (lib : Library) marker (ws : List String) => do
    let (marked,rest) := ws.partition (·.startsWith marker)
    match marked with
    | [] => pure (rest, none)
    | [one] => lib.requireImport imports; pure (rest, some (one.drop marker.length))
    | _ => throw s!"duplicate '{marker}' capability"
  let (ws,pub) ← extract .publication "@pub:" words
  let (rest,txn) ← extract .transaction "@txn:" ws
  return (if rest.isEmpty then ["-"] else rest, pub, txn)

private def named (category : String) (cases : List (String × α)) (s : String) : Result α :=
  (cases.lookup s).elim (.error s!"unknown {category} '{s}'") .ok

private def signaturePart (imports : List Library) (words : List String) := do
  let (rest, a, p) ← markers imports words
  let a ← a.mapM <| named "publication state" [
    ("root",AtomicLibrary.Ty.root),("writer",.writer),("reader",.reader),("granted",.granted),("observed",.observed)]
  let p ← p.mapM <| named "transaction state" [
    ("fresh",ProtocolLibrary.Ty.live .fresh),("uncertain",.live .uncertain),("committed",.live .committed),
    ("abandoned",.live .abandoned),("empty",.empty),("settled",.settled)]
  return (rest,a,p)

private def signature (imports : List Library) (s : SignatureNames) : Result (Signature Ctx) := do
  let (inputs,a,p) ← signaturePart imports s.entry
  let (outputs,yesA,yesP) ← signaturePart imports s.success
  let (errors,noA,noP) ← signaturePart imports s.failure
  let base ← LinkFrontend.signature imports ⟨inputs,outputs,errors⟩
  return ⟨base.locals,(base.entry,a,p),((base.exits.1,yesA,yesP),(base.exits.2,noA,noP))⟩

private def frameCut (choice : Option String) : Result (Frame.Cut Unit) :=
  named "capability cut" [("left",.left),("right",.right),("split",.inner ())] (choice.getD "left")

private def cut (imports : List Library) (locals words : List String) : Result Cut := do
  let (rest,a,p) ← markers imports words
  return (← LinkFrontend.cut imports locals rest, ← frameCut a, ← frameCut p)

private def libraryPrimitive (lib : Library) (locals words : List String) : Result Op := do
  match lib, words with
  | .channel, _ => return .inl (← LinkFrontend.channelPrimitive locals words)
  | .publication, ["publish", n] =>
    let some value := n.toNat? | throw "publication payload must be a natural literal"
    return .inr (.inl (.publish value))
  | .publication, ["acquire"] => return .inr (.inl .poll)
  | .publication, ["read"] => return .inr (.inl .read)
  | .transaction, ["poll-cancel"] => return .inr (.inr .poll)
  | .transaction, ["submit"] => return .inr (.inr (.invoke .submit))
  | .transaction, ["reconcile"] => return .inr (.inr (.invoke .reconcile))
  | .transaction, ["abandon"] => return .inr (.inr (.invoke .abandon))
  | .transaction, ["finish-applied"] => return .inr (.inr (.finish .applied))
  | .transaction, ["finish-unapplied"] => return .inr (.inr (.finish .unapplied))
  | _, _ => throw s!"unknown {lib.name} instruction or wrong operands: '{String.intercalate " " words}'"

private def primitive (imports : List Library) (locals words : List String) : Result Op := do
  let name :: args := words | throw "expected an instruction"
  match name.splitOn "." with
  | [_] => return .inl (.system (← systemPrimitive locals words))
  | [ns, op] =>
    let lib ← Library.resolve ns
    lib.requireImport imports
    libraryPrimitive lib locals (op :: args)
  | _ => throw s!"invalid instruction name '{name}'"

abbrev Checked := Compiled Standard.rules

/-- A compact call passes the callee's declared slot prefix and capabilities.
    Capabilities absent from its signature stay in the caller's frame. -/
private def callCut (entry : Ctx) : Cut :=
  ((entry.1.1.length, entry.1.2), if entry.2.1.isSome then .left else .right,
    if entry.2.2.isSome then .left else .right)

def compileDocument (doc : Frontend.Document) : Frontend.Result Checked :=
  elaborate Standard.rules (fun imports => ⟨signature imports, primitive imports, cut imports, callCut⟩) doc

def compile (source : String) : Frontend.Result Checked := do
  compileDocument (← Frontend.parse source)

private def entryCtx (n : Nat) : Ctx :=
  ((List.replicate n .vacant, .both), some .root, some (.live .fresh))

def Closed (t : Ctx) : Prop := System.Kind.owner ∉ t.1.1 ∧ t.1.2 = {} ∧
  t.2.1 = some .observed ∧ t.2.2 = some .settled

structure Executable (p : Checked) where
  mainId : Nat
  decl : Proc Ctx Op Cut
  lookup : p.core[mainId]? = some decl
  fresh : decl.entry = entryCtx decl.entry.1.1.length
  terminal : ∀ b, Closed (pick decl.exits b)

private theorem initialized (n id : Nat) : (Standard.model 1 Standard.ticket id).rep
    (Standard.territory n) (entryCtx n) (Standard.initial n id) Standard.shared := by
  exact ⟨⟨System.initial_rep n, ⟨rfl,fun _ h => h,fun _ _ => rfl,by simp [Standard.initial]⟩⟩,
    Frame.Rep.held True.intro, Frame.Rep.held ⟨rfl,rfl,rfl,rfl⟩⟩

/-- The image returned by parsing a Standard executable runs without faults on
    every finite schedule. Either declared exit represents a closed service. -/
theorem executable_safe {p : Checked} (e : Executable p) (id : Nat) (turns : List (Turn Event)) :
    let n := e.decl.entry.1.1.length
    let m := Standard.model 1 Standard.ticket id
    ∃ s g, run (Standard.runtime 1 Standard.ticket) p.image
        (.active e.mainId 0 (Standard.initial n id)) Standard.shared turns = some (s,g) ∧
      m.world g ∧ ∀ b x, s.result? = some (b,x) →
        m.rep (Standard.territory n) (pick e.decl.exits b) x g ∧ Standard.Closed Standard.ticket id x g := by
  have world : (Standard.model 1 Standard.ticket id).world Standard.shared :=
    ⟨⟨True.intro,Channel.initial_valid _ _⟩,Publish.empty_valid _,⟨by decide,Or.inl rfl⟩⟩
  obtain ⟨s,g,ran,_,ok,returns⟩ := Language.checked_run (Standard.laws 1 Standard.ticket id)
    p.admitted e.lookup (e.fresh ▸ initialized _ id) world turns
  refine ⟨s,g,p.sameInstructions ▸ ran,ok,?_⟩
  intro b x out
  obtain ⟨released,closed,observed,settled⟩ := e.terminal b
  exact ⟨returns b x out,Standard.closed_return (returns b x out) ok released closed observed settled⟩

end Vive.StandardFrontend
