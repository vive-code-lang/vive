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

/-- Syntax deferral for anchored roles. Unlike the word-resident candidate, a
    public no-finalizer resource may carry a same-module explicit provider
    acquisition of the anchored shape: one finalized view parent, scalar value
    parameters, an explicit provider target and a success-only output naming
    the role. This does not register anything; the real catalog must establish
    an anchored nominal through the provider binding before the role exists. -/
def candidateAnchoredRole (decls : Array Decl) (role : Decl) : Bool :=
  (role.value matches .resource none) && decls.any fun d =>
    if let .function fn := d.value then
      fn.typeParameters.isEmpty && fn.effects.isNone &&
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
