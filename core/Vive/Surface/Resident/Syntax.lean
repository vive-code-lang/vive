-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Declarations

namespace Vive.Surface.Resident

/-- Syntax deferral only. The actual catalog must certify every proposed role. -/
def candidateRole (decls : Array Decl) (role : Decl) : Bool :=
  !role.isPublic && (role.value matches .resource none) && decls.any fun d =>
    if let .function fn := d.value then
      !d.isPublic && fn.typeParameters.isEmpty && fn.effects.isNone &&
      (fn.body matches .provider ..) &&
      (fn.result.any fun t => match t with
        | .result good _ => good.text == role.name.text
        | _ => false) &&
      (fn.params.filter (fun p => p.mode == .view)).size == 1 &&
      fn.params.any (fun p => p.mode == .view && p.type.any (fun t => match t with
        | .named parent => decls.any (fun owner => owner.name.text == parent.text &&
            (owner.value matches .resource (some _)))
        | _ => false)) &&
      fn.params.all (fun p => p.type.isSome && (p.mode == .view || p.mode == .value))
    else false

end Vive.Surface.Resident
