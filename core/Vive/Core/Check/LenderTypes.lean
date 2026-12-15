-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallAccess

/-! Resolve the lender of a view whose declaration omits its origin. -/
namespace Vive.Core

private def unique (xs : List Field) := match xs with | [x] => some x.name | _ => none

/-- Choose once from the highest-priority carrier present. A tie stays ambiguous. -/
private def byteLender (refs : List Field) := Thunk.mk fun _ =>
  let direct := refs.filter (·.ty.directByteRoot)
  if !direct.isEmpty then unique direct
  else
    let tables := refs.filter (·.ty == .slice .bytes)
    unique (if tables.isEmpty then refs.filter (·.ty.storedByteRoot) else tables)

/-- For a typed result, prefer an exact descriptor or a byte carrier.
    A unique remaining window may lend a projected field. -/
def loanSource? (sources : List Field) : Option (Ty → Option String) := do
  let first :: rest := sources | none
  if rest.isEmpty then return fun t => if t.acceptsLoanOrigin first.ty then some first.name else none
  let matchesFor := fun (ty : Ty) => sources.filter (ty.acceptsLoanOrigin ·.ty)
  let refs := matchesFor (.ref .word)
  let shared := sources.filter (·.ty.isWindow)
  let writable := matchesFor .mutbytes
  let raw := shared.filter (·.ty.isByteView)
  let mutable := writable.filter (·.ty.isByteView)
  let mut typed : Std.HashMap Ty (List Field) := {}
  for x in shared do
    if x.ty.isTypedView then typed := typed.alter x.ty fun prev => some (x :: prev.getD [])
  let octets := byteLender refs
  return fun ty =>
    if shared.isEmpty && ty.readsOctets then octets.get
    else if ty.isTypedView then
      match (if ty.isExclusiveView then mutable else raw), typed.getD ty [] with
      | [], [] => unique (if ty.isExclusiveView then writable else shared)
      | [], xs | xs, [] => unique xs
      | _, _ => none
    else if ty.isWindow then unique (if ty.isExclusiveView then writable else shared)
    else unique refs

end Vive.Core
