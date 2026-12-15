-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Group
import Vive.Core.Native.ScalarC.Body

/-! Common worker evidence for exported entry points. The root metadata
    names the same parsed definition in both cases. A group additionally
    carries the typing context used to validate its argument transfers. -/
namespace Vive.Core.Native.ScalarC
open Vive.C.Scalar

/-- A body certificate is indexed by the selected procedure and its parsed definition. -/
abbrev BodyFamily := Checked → String → String → C.TranslationUnit → CheckedProc → Worker → Type

inductive Bodies (p : Checked) (name symbol : String) (u : C.TranslationUnit) (q : CheckedProc) (w : Worker)
    (extra : Group.Extra p u.definitions := Group.Closed) where
  | isolated (proof : Body q w)
  | linked (g : Group.Image p name symbol u notes extra) (typed : Typing.WellTyped p name notes)
      (source : g.root.proc = q) (target : g.root.worker = w)

namespace Bodies
variable {p : Checked} {name symbol : String} {u : C.TranslationUnit} {q : CheckedProc} {w : Worker}

theorem signature (e : Bodies p name symbol u q w extra) : Workers.Signature q w := by
  cases e with
  | isolated proof => exact proof.signature
  | linked g _ src dst => rw [←src,←dst]; exact g.root.entry.2.1

def pcs : Bodies p name symbol u q w extra → List Nat
  | .isolated proof => proof.pcs
  | .linked g .. => g.root.pcs

def blockCount : Bodies p name symbol u q w extra → Nat
  | .isolated proof => proof.pcs.length
  | .linked g .. => (g.members.map (·.pcs.length)).sum

def workerCount : Bodies p name symbol u q w extra → Nat
  | .isolated _ => 1
  | .linked g .. => g.members.length

end Bodies

abbrev UnitImage (p : Checked) (name symbol : String) (u : C.TranslationUnit)
    (extra : Group.Extra p u.definitions := Group.Closed) :=
  Image p name symbol u (fun q w => Bodies p name symbol u q w extra)

def UnitImage.isolated (v : Image p name symbol u) : UnitImage p name symbol u :=
  v.withRules (.isolated (.exact v.certificate))

def Group.Image.asImage (g : Group.Image p name symbol u notes extra) {evidence : CheckedProc → Worker → Type}
    (rules : evidence g.root.proc g.root.worker) : ScalarC.Image p name symbol u evidence :=
  let d := g.root.definition
  have found : p.findProc? name = some g.root.proc := by simpa only [g.requested] using g.root.source
  ⟨g.root.proc,found,⟨d.text,d.worker,d.member,d.parsed,d.named.trans (congrArg Prod.snd g.requested)⟩,
    rules,g.helpers g.root g.first,by simpa only [g.requested] using g.root.resolved⟩

def UnitImage.linked (g : Group.Image p name symbol u notes extra) (typed : Typing.WellTyped p name notes) :
    UnitImage p name symbol u extra :=
  g.asImage (.linked g typed rfl rfl)

/-- Preserve individual worker certificates and consult the group
    validator for callers. The supplied typing evidence always belongs
    to the context used for the group argument routes. -/
def inspectBodies (p : Checked) (name symbol : String) (u : C.TranslationUnit) (notes : Typing.Notes) :
    Result (Typing.WellTyped p name notes → UnitImage p name symbol u) := do
  match inspectBody p name symbol u with
  | .ok single => return fun _ => single.withRules (.isolated single.certificate)
  | .error why =>
    unless (p.findProc? name).any Workers.hasCalls do throw why
    let group ← Group.inspectUnit p name symbol u notes
    return fun typed => .linked group typed

end Vive.Core.Native.ScalarC
