-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Public
import Vive.Compiler.Coverage.GrantedViews
import Vive.Compiler.Rendered.Authority

/-!
# Conditional public exports

The regular report describes the default host request. Its companion
uses a preview with the precise declaration-origin list and checks
the public semantics of that product. The authority theorem governs
every choice of grants by the host, including the empty list.
-/
namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)

private def payload (input g : Checked) (q : CheckedProc) (types : Typing.CheckResult g q.decl.name) (units : Products)
    (product : C.Export) : Value :=
  let fallback := fun () => renderedExport input g q types {units with external := Thunk.pure (.ok product)}
  if q.decl.args.all (·.ty == .word) then
    match serviceReport q g units.lowering.get product with
    | .ok claim => claim
    | .error why =>
      if let some (.object fields) := fallback () then
        match fields.lookup "status" with
        | some (.string "proved") | some (.string "conditional") => .object fields
        | _ => unsupported g q.decl.name none why
      else unsupported g q.decl.name none why
  else (fallback ()).getD (unsupported g q.decl.name none "unsupported public signature")

private def qualified (names : List String) : Value → Value
  | .object fields =>
    let fields := fields.map fun
      | ("status",.string "proved") => ("status",.string "conditional")
      | ("theorems",.array refs) => ("theorems",.array (.string "ViveProofs.Exports.Authority.issues_iff" :: refs))
      | ("claims",.array items) => ("claims",.array
          (.string "The host request emits this exact C product if and only if its grant list contains every required name" :: items))
      | ("assumptions",.array items) => ("assumptions",.array (.string "The host explicitly supplies the listed module grants" :: items))
      | pair => pair
    .object (("requiredGrants",encode names) :: fields)
  | report => report

/-- The public payload and view inspections use the same granted product. -/
private def preview (input graph : Checked) (root : String) : Option ((C.Export → Value) → Value) :=
  match required : Rendered.Authority.required graph with
  | .error _ | .ok [] => none
  | .ok names =>
    match Rendered.Authority.preview publicRequest input graph root required with
    | .ok p => some fun inspect => qualified names (inspect p.product)
    | .error e => some fun _ => withField (unsupported graph root none e) "requiredGrants" (encode names)

def publicReports (input graph : Checked) (q : CheckedProc) (types : Typing.CheckResult graph q.decl.name)
    (units : Products) (grants := true) : List (String × Value) :=
  let reports := viewReports graph q types units
  let views := reports.map (·.views)
  let onlyWords := views.isSome && q.decl.args.all (·.ty == .word)
  let result := if onlyWords then views else renderedExport input graph q types units
  let scalar := grants && views.isSome && (Native.ViewC.shape q).isSome
  let preview? := if grants && (result.isSome || scalar) then preview input graph q.decl.name else none
  let granted := if result.isSome then preview?.map (· (payload input graph q types units)) else none
  let grantedView := if scalar then preview?.map (· (inspectGrantedViews graph q.decl.name units)) else none
  let linked := if onlyWords then none else reports.bind (fun r => r.linked ())
  let entry := result.orElse fun _ => linked
  let views := match result, linked with
    | some _, some l => views.map (withField · "linked" l)
    | _, _ => views
  entry.toList.map ("renderedExport", ·) ++ granted.toList.map ("grantedExport", ·) ++
    views.toList.map ("renderedViews", ·) ++ grantedView.toList.map ("grantedViews", ·)

end Vive.Compiler.Coverage
