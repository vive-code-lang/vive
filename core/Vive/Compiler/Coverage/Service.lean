-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Product
import Vive.Compiler.Correspondence

/-! The service verdict compares the stock report at the original
entry with the graph selected for the issued C service wrapper.
An interpreted input supplies the additional source-to-linked result. -/
namespace Vive.Compiler.Coverage
open Core ProofReport
open Correspondence (Reader)
open JsonOutput (Value encode)

structure ServiceInput (reader : Reader) (graph : Checked) (named : Correspondence.Selection.Names) (linked : Checked) where
  selection : Correspondence.Selection.Validation reader.src reader.input graph named "main"
  prepared : Correspondence.Selection.validate reader.src reader.input graph named "main" = .ok selection
  whole : Correspondence.Whole.Certificate reader.catalog selection
  retained : Correspondence.Whole.certify reader.catalog selection = .ok whole
  public : Service.Same whole.meaning linked

def serviceInput (reader : Reader) (graph : Checked) (named : Correspondence.Selection.Names) (linked : Checked) :
    Result (ServiceInput reader graph named linked) := do
  match prepared : Correspondence.Selection.validate reader.src reader.input graph named "main" with
  | .error why => throw why
  | .ok v =>
    match retained : Correspondence.Whole.certify reader.catalog v with
    | .error why => throw why
    | .ok w => return ⟨v,prepared,w,retained,(← Service.compare w.meaning linked).down⟩

private def statement (interpreted : Bool) :=
  let lemmas := ["Vive.Compiler.Service.exact_iff","Vive.Compiler.Service.Product.reference",
    "Vive.Compiler.Service.Product.executable","Vive.Compiler.Service.Product.lowering"]
  let claims := ["The linked entry and the graph prepared for the emitted service have the same public service text or diagnostic",
    "The selected reference invocation uses the actual service option parser and the issued native executable contains the recorded service lowering",
    "The report comparison includes each row, bank, epoch, saved word and receipt, and the final protocol observations"]
  let scope := ["Every launch configuration, including any denial bank and epoch, at the public budget of 100000 stock scheduler ticks",
    "Both worker graphs are interpreted by Service.run with its declared grants, vacant slots, byte data and reference fallback for assembly",
    "The C worker semantics, C compiler, linked runtime and host are separate boundaries"]
  if interpreted then
    proved (lemmas ++ ["Vive.Compiler.Service.Product.interpreted","Vive.Compiler.Service.Product.source_reference"])
      (claims ++ ["The retained source interpretation has the same public report as both worker graphs"]) scope
  else proved lemmas claims scope

def serviceExecution (p graph : Checked) (reader : Reader) (named : Correspondence.Selection.Names) (name : String) : Option Value :=
  if name != "main" || !(Service.entry graph).isOk then none else
  let mode := if Service.selected p then "default" else "observe"
  let body := match Service.product p with
    | .error why => unsupported graph name none why
    | .ok c =>
      let claim := match serviceInput reader graph named c.graph with
        | .ok _ => withField (statement true) "serviceInput" (encode "interpreted")
        | .error why =>
          let claim := withField (statement false) "serviceInput" (encode "linked")
          withField claim "interpretationFailure" (encode why)
      withField claim "launchProfiles" (encode c.launches.values.length)
  some (withField body "serviceMode" (encode mode))

end Vive.Compiler.Coverage
