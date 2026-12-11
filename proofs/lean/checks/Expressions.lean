-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Classification
import Lean
import Vive.Core.SSA.Physical
import ViveProofs.Expressions.Document
import ViveProofs.Expressions.Hosted
import ViveProofs.Expressions.Components
import ViveProofs.Expressions.Packages.Execution
import ViveProofs.Expressions.Resources
import ViveProofs.Expressions.Results

-- An adapter can call the same worker several times before its last helper.
open Vive.Core in
run_cmd
  let worker (name : String) (targets : List String) : CheckedProc :=
    let calls : List Instr := targets.zipIdx.map fun (t,i) => .step (.call t [] [] []) (i+1) (i+1)
    { decl := { (default : Proc) with name }, graph := SSA.physical (calls.toArray.push (.ret true)) }
  let p : Checked := { records := [], procs := [worker "start" ["relay"],
    worker "relay" ["one","one","one","two"], worker "one" [], worker "two" []] }
  let verify : Vive.Compiler.Correspondence.Lexical.Verifier (fun _ => (none : Option Unit)) := {
    read := fun _ => .error "unused", size := 3, calls := fun k => if k == "start" then ["one","two"] else [] }
  unless verify.tail p id "start" == ["one","two"] do
    throwError "repeated calls in an adapter hid a lexical dependency"

open Vive.Compiler.Correspondence.Lexical
open ViveProofs.Expressions

run_cmd
  -- At 10 the first operand refuses. Advancing to the second operand
  -- would enter a loop that keeps testing the same input.
  let path := "../../surface/tests/programs/scalars.vive"
  let text ← IO.FS.readFile path
  let name := "evaluation_order"
  let cert ← IO.ofExcept (Document.certifyText text name)
  let _ ← IO.ofExcept (Convergence.certify (.ok (Borrowed.Program.ofModule cert.front.checked)) "control" cert.graph.procs.length)
  let original := Program.ofModule cert.front.checked
  unless original.execute 2 (some name) [10] == some ([⟨"bump",[10],none⟩],none) do
    throwError "expected refusal from the first operand"
  let changed := text.replace "first(bump(n), stall(n))" "first(stall(n), bump(n))"
  let table := fun (s : String) => Classification.classify
    (Components.standalone ⟨[(path,s)],∅,∅,∅⟩) name cert.graph.procs.length s.utf8ByteSize s.utf8ByteSize
  let some a := table text | throwError "missing classification of the ordered operands"
  if let .inr _ := a.assess then throwError "ordered operands must terminate on all inputs"
  let some b := table changed | throwError "missing classification of the exchanged operands"
  let .inr loop_ := b.assess | throwError "the exchanged operands should encounter a cycle"
  unless loop_.args == [10] do throwError "incorrect input for the divergent operand"
  let input ← IO.ofExcept (Vive.Compiler.fromSource changed)
  let (graph, names) ← IO.ofExcept (input.prepareRoots name)
  if (certifyFrontend cert.front graph names name name).isOk then
    throwError "accepted a selected worker that evaluates the divergent operand first"

  -- The saved count survives assignment to the variable supplying it.
  let files ← Vive.Source.load "../../surface/tests/count-iteration/program.vive"
  let counted ← IO.ofExcept (Document.certifyFiles files "capture_bound")
  let _ ← IO.ofExcept (Convergence.certify (Components.standalone (.capture files)) "capture_bound" counted.graph.procs.length)
  let model := Program.ofModule counted.front.checked
  unless model.execute 6 (some "capture_bound") [4,0,0] == some ([],some 4) do
    throwError "expected four visits to the captured range"

  -- The remainder can be published when the mathematical quotient
  -- exceeds the signed carrier. Each operation has its own guard.
  let divided ← Vive.Source.load "../../surface/tests/numeric/signed/divmod/source.vive"
  for (name, expected) in [("quotient",none),("remainder",some (0 : UInt64))] do
    let division ← IO.ofExcept (Document.certifyFiles divided name)
    let actual := (Program.ofModule division.front.checked).execute 1 (some name) [UInt64.ofNat (2^63),-1]
    unless actual == some ([],expected) do throwError "unexpected signed {name} at min / −1"

  -- The public outcome has four alternatives. Forwarding preserves
  -- its active record and its zero padding through both calls.
  let packets ← Vive.Source.load "../../surface/tests/records/outcomes/public/packets.vive"
  let forwarded ← IO.ofExcept (Document.certifyFiles packets "forward_reply" (form := .vector))
  let p := Program.ofModule forwarded.front.checked
  unless (p.evaluate 2 (some "forward_reply") [17,1]).map Prod.snd == some (some [0,17,1,0]) do
    throwError "incorrect payload through the nested outcome call"
  unless p.evaluate 1 (some "copy_reply") [0,17,1,1] == some ([],none) do
    throwError "accepted nonzero padding in a public outcome"

  -- Replacing the scrutinee leaves the previously bound payload intact.
  let bindings ← Vive.Source.load "../../surface/tests/pattern-bindings/program.vive"
  let pattern ← IO.ofExcept (Document.certifyFiles bindings "snapshot_value" (form := .vector))
  unless (Program.ofModule pattern.front.checked).execute 1 (some "snapshot_value") [1,6] == some ([],some 6) do
    throwError "lost the saved payload after replacing its source"

  -- An error in the first operand publishes before the overflowing
  -- second operand can execute. Swapping them produces ordinary refusal.
  let failures ← Vive.Source.load "../../surface/tests/propagation/program.vive"
  for (name,v) in [("error_first",some [1,5]),("trap_first",(none : Option Packet))] do
    let ordered ← IO.ofExcept (Document.certifyFiles failures name (form := .vector))
    let actual := (Program.ofModule ordered.front.checked).evaluate 2 (some name) [1,4,5]
    unless actual.map Prod.snd == some v do throwError "incorrect early exit in {name}"

  -- The index and value computations both edit the borrowed bytes.
  -- Their edits precede the failing store at index two.
  let bytes ← Vive.Source.load "../../surface/tests/libraries/byte-stores/source.vive"
  let edited ← IO.ofExcept (Views.certifyFiles bytes "ordered")
  let args : Borrowed.Actuals := [.view (.bytes ⟨0,1,2⟩),.word 2,.word 0]
  let mem : Vive.Core.Reference.Memory := {regions := #[ByteArray.mk #[99,8,2,71]]}
  let some (_,none,final) := (Borrowed.Program.ofModule edited.front.checked).evaluate 2 "ordered" args mem
    | throwError "expected an out-of-bounds store refusal"
  unless final.regions[0]!.data == #[99,9,11,71] do throwError "lost or reordered writes before the refused store"

  -- The element must fit Digit even though masking would make the result fit.
  let text := "module digit; domain Digit=0..9; key(x:Digit)->Digit {return x;}
    pub read(view src:Bytes)->Digit {return key(src[0] & 1);}"
  let checked ← IO.ofExcept (Views.certifyText text "read")
  let args : Borrowed.Actuals := [.view (.bytes ⟨0,0,1⟩)]
  let some (_,none,_) := (Borrowed.Program.ofModule checked.front.checked).evaluate 2 "read" args mem
    | throwError "accepted an out-of-domain argument"

  -- The mutable window starts inside a borrowed subregion.
  let slice ← IO.ofExcept (Views.certifyFiles bytes "window")
  let args : Borrowed.Actuals := [.view (.bytes ⟨0,1,2⟩),.word 1,.word 2,.word 0,.word 7]
  let some (_,some [7],final) := (Borrowed.Program.ofModule slice.front.checked).evaluate 2 "window" args mem
    | throwError "expected a successful store inside the slice"
  unless final.regions[0]!.data == #[99,8,7,71] do throwError "incorrect nested byte offset"

  -- The imported callee checks the first word of the projected
  -- interval. The generated frame restores the borrowed parent.
  let words ← Vive.Source.load "../../surface/tests/libraries/word-spans/module-dag/right.vive"
  let slice ← IO.ofExcept (Views.certifyFiles words "small")
  let args : Borrowed.Actuals := [.view (.words #[256,23].toSubarray),.word 1,.word 2]
  let some (_,some [23],_) := (Borrowed.Program.ofModule slice.front.checked).evaluate 2 "small" args {}
    | throwError "incorrect projection into the imported callee"

  -- Two authored entry points in this module use the same span frame.
  let shared ← Vive.Source.load "../../surface/tests/libraries/word-spans/values/source.vive"
  discard <| IO.ofExcept (Views.certifyFiles shared "parent_reuse")

  -- Denying a launch skips the workers, including a child whose
  -- input would have trapped. With admission all four values join.
  let tasks ← Vive.Source.load "../../surface/tests/concurrency/scopes/source.vive"
  let group ← IO.ofExcept (Views.certifyFiles tasks "run")
  let model := Borrowed.Program.ofModule group.front.checked
  let xs := fun n => ([n,2,3,4].map Borrowed.Actual.word)
  let denied := model.serial {admitParallel := false}
  unless ((denied.evaluate 8 "run" (xs 10) {}).map (·.2.1)) == some (some [1,0]) do
    throwError "incorrect launch error"
  unless ((model.evaluate 8 "run" (xs 1) {}).map (·.2.1)) == some (some [0,4321]) do
    throwError "incorrect observation after joining the four workers"

  -- The middle partition is empty. The later worker writes only
  -- its own suffix of the borrowed subregion.
  let parts ← Vive.Source.load "../../surface/tests/concurrency/scopes/partition.vive"
  let group ← IO.ofExcept (Views.certifyFiles parts "run")
  let xs : Borrowed.Actuals := [.view (.bytes ⟨0,1,2⟩),.word 1,.word 1]
  let some (_,some [0,101],final) := (Borrowed.Program.ofModule group.front.checked).evaluate 8 "run" xs mem
    | throwError "incorrect empty middle partition"
  unless final.regions[0]!.data == #[99,1,3,71] do throwError "incorrect partition offset"

  -- A supplied worker can write the borrowed cell and still publish
  -- an ordinary error. Both effects survive the caller's return.
  let lib := "../../surface/tests/libraries/mutable-bytes/"
  let snap ← ViveProofs.Supplied.Snapshot.load (lib ++ "candidate.vive") (lib ++ "provider.vive")
  let entry ← IO.ofExcept (Clients.certify snap "refuse")
  let xs : Borrowed.Actuals := [.view (.bytes ⟨0,1,2⟩),.word 1,.word 47]
  let some (_,some [1,19],final) := entry.front.meaning.evaluate 4 "refuse" xs mem
    | throwError "incorrect refusal from supplied worker"
  unless final.regions[0]!.data == #[99,8,47,71] do throwError "incorrect write before refusal"

  -- The checksum lends one byte per outer iteration and runs an
  -- eight-step inner loop for each accepted provider result.
  let packet := "../../surface/tests/libraries/borrowed-bytes/modules/packet/"
  let snap ← ViveProofs.Supplied.Snapshot.load (packet ++ "crc32_bytes.vive") (packet ++ "provider.vive")
  let entry ← IO.ofExcept (Clients.certify snap "window")
  let xs : Borrowed.Actuals := [.view (.bytes ⟨0,0,11⟩),.word 1,.word 10]
  let mem : Vive.Core.Reference.Memory := {regions := #["$123456789$".toUTF8]}
  unless ((entry.front.meaning.evaluate 256 "window" xs mem).map (·.2.1)) == some (some [1,0xcbf43926]) do
    throwError "incorrect CRC-32 of the selected window"

  -- The first field of the selected Pair calls the host and then
  -- fails its nominal check. Evaluation finishes after that call.
  let snap ← ViveProofs.Supplied.Snapshot.load "../../surface/tests/record-match-value/candidate.vive"
    "../../surface/tests/modules/owning-call-arguments/trace/native.vive"
  let entry ← IO.ofExcept (Clients.certify snap "run_effect" (enabled := true))
  let fn : HostFrame.ProviderFn (List UInt64) := fun _ slots m log => do
    let [some (Vive.Core.Reference.Value.word tag),none] := slots.toList | none
    return (⟨false,#[none,none],m⟩,log ++ [tag])
  let p := entry.front.meaning.on (.host true (HostFrame.oracle fn))
  let some (_,none,_,tags) := p.evaluate 16 "run_effect" [.word 0,.word 1] ({},[])
    | throwError "unexpected value after host reply"
  unless tags == [10,20] do throwError "incorrect host invocation order"

  -- Equal-length operands differ after two packed words. The supplied
  -- comparison borrows both prefixes and reaches the later byte.
  let snap ← ViveProofs.Supplied.Snapshot.load "../../surface/std/bytes.vive" "../../core/std/byte_order.vive"
  let proof ← IO.ofExcept (Components.certify snap "compare")
  let _ ← IO.ofExcept (Convergence.certify (Components.program snap) "compare" proof.graph.procs.length)
  let model := Components.meaning proof.front
  let xs : Borrowed.Actuals := [.view (.bytes ⟨0,1,24⟩),.view (.bytes ⟨1,0,24⟩)]
  let mem : Vive.Core.Reference.Memory := {regions := #["$abcdefghijklmnopqrstuvwx".toUTF8,"abcdefghijklmnopqrStuvwx".toUTF8]}
  unless ((model.evaluate 90 "compare" xs mem).map (·.2.1)) == some (some [2]) do
    throwError "incorrect lexical ordering over borrowed prefixes"

  -- Both the packed scan and its outer loop require a positive stride
  -- bounded by the remaining input, including the partial final window.
  let snap ← ViveProofs.Supplied.Snapshot.load "../../surface/tests/libraries/utf8/source.vive" "../../core/std/utf8.vive"
  let proof ← IO.ofExcept (Components.certify snap "validate")
  let _ ← IO.ofExcept (Convergence.certify (Components.program snap) "validate" proof.graph.procs.length)

  -- Reconstruct the raw place helper from its defining text. Compare
  -- the changed source against the previously selected worker.
  let files ← Vive.Source.load "../../core/tests/integration/typed_modules/mixed.vive"
  let proof ← IO.ofExcept (Components.certifyFiles files "round")
  let docs := Documents.capture files
  let changed := docs.texts.map fun (path,t) => (path,t.replace "x +% 1" "x +% 2")
  let src ← IO.ofExcept (Clients.standalone {docs with texts := changed})
  if (Borrowed.certifyComponents src.client src.library proof.graph proof.names "round" "round" src.direct).isOk then
    throwError "matched an earlier worker to a changed helper"

run_cmd do
  -- The client's finalizer uses the leaf denoted by the supplied text.
  let dir := "../../surface/tests/"
  let path := dir ++ "pattern-scope-composition/sources/budgets/normalized-over/entry.vive"
  let provider := dir ++ "resources/count-iteration/preserved/provider.vive"
  let snap ← ViveProofs.Supplied.Snapshot.load path provider
  let cert ← IO.ofExcept (Resources.certify snap "run")
  let _ ← IO.ofExcept cert.protocol
  let source := Clients.Text.capture snap
  let changed := source.library.texts.map fun (p,t) => (p,t.replace "vloop_close" "other_close")
  let replacement : Resources.Text := .client {source with library.texts := changed}
  let meaning ← IO.ofExcept (replacement.read "run")
  if (Resources.verify meaning cert.graph cert.names "run" "run").isOk then
    throwError "accepted a different supplier for the client's finalizer"

open Vive Vive.Compiler in
run_cmd do
  let mod := "task_projection"
  let spec : Surface.Package.ModuleSpec := {name := mod,«interface» := some "api.vive",surface := some ["policy.vive"]}
  let r : Package.SourceRequest := {identity := mod ++ "@1",directory := "../../surface/tests/package-interop/task-projection",
                                    sources := [],logicalModules := some [spec]}
  let t ← Packages.Text.load r
  let admitted ← Package.admitSources r [] []
  let units := [admitted.product.image]
  let name := t.key mod "choose"
  let _ ← IO.ofExcept (Packages.certifyText t units name)
  let src := (← IO.ofExcept (t.get "policy.vive")).replace "Other(0)" "Other(21)"
  let changed := {t with files := t.files.insert "policy.vive" src}
  let p ← IO.ofExcept changed.program
  let some (_,some [1,21],_) := p.evaluate 10 name [.word 0] {} | throwError "lost the edited alternative"
  if (Packages.certifyText changed units name).isOk then throwError "accepted a changed split payload"

run_cmd do
  let path := "../../surface/tests/propagation/program.vive"
  let files ← Vive.Source.load path
  let source ← IO.ofExcept (Clients.standalone (.capture files))
  let key := "direct"
  let _ ← IO.ofExcept (ViveProofs.Expressions.Results.file (.capture files) key)
  let p := Components.meaning source
  let some leaf := p "choose" | throwError "missing Result helper"
  let body := Block.ret (Vive.Surface.Site.atPosition 1 1) (some (.tuple [.lit 1,.lit 9]))
  let changed : Borrowed.Definition := {leaf with decl.body.body := body}
  let bad : Borrowed.Program := {p with find := fun k => if k == "choose" then some changed else p k}
  -- The malformed leaf publishes Err(9), outside the declared 0..7.
  let some (_,some [1,9],_) := bad.evaluate 20 key [.word 1,.word 2,.word 3] {} | throwError "missing propagated error"
  let group := Vive.Compiler.Correspondence.Lexical.Results.group bad.find ["choose",key,"overflow"]
  if (group.root key).isOk then throwError "retained a caller relying on an unproved helper result"
  let _ ← IO.ofExcept (group.root "overflow")

run_cmd
  let text := "module flip; pub domain Small=-4..4;
    read(x:Small)->Small { return x; }
    pub twice(x:Small)->Small { return ~~read(x); }"
  let cert ← IO.ofExcept (Document.certifyText text "twice")
  let program := Program.ofModule cert.front.checked
  for (input,expected) in [(3,some 3),(4,none)] do
    let some ([_],out) := program.execute 4 (some "twice") [input]
      | throwError "expected one evaluation of the complement operand"
    unless out == expected do throwError "wrong intermediate complement check"
