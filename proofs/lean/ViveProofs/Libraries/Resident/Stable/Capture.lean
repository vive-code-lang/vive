-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Default
import ViveProofs.Libraries.Resident.Capture

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Stable

structure NaturalWorker (rs : List Record) (p : Checked) (q : CheckedProc) where
  ty : Ty
  params : q.decl.args.map (·.ty) = [.buf ty,.word,.word]
  implementation : Default rs p q ty

structure PolicyWorker (p : Checked) (q : CheckedProc) where
  ty : Ty
  policy : Ty
  params : q.decl.args.map (·.ty) = [.buf ty,.word,.word,.ref policy]
  implementation : Sorting.Layout p q

abbrev naturalName := "slice_sort"
abbrev policyName := "slice_sort_by"

def natural? (rs : List Record) (p : Checked) (q : CheckedProc) : Option (NaturalWorker rs p q) :=
  match h : (q.decl.args.map (·.ty) : List Ty) with
  | [.buf ty,.word,.word] => do
    let impl ← read rs p q ty
    return ⟨ty,h,impl⟩
  | _ => none

def policy? (p : Checked) (q : CheckedProc) : Option (PolicyWorker p q) :=
  match h : (q.decl.args.map (·.ty) : List Ty) with
  | [.buf ty,.word,.word,.ref policy] => do
    let impl ← Sorting.inspect p q
    return ⟨ty,policy,h,impl⟩
  | _ => none

def family : Family :=
  { ordinary := ⟨naturalName,NaturalWorker,natural?⟩, supplied := ⟨policyName,fun _ => PolicyWorker,fun _ => policy?⟩ }

abbrev applies := family.applies
abbrev Verified := family.Verified
abbrev Certificate := family.Certificate
abbrev check := family.check
abbrev certify := family.certify

end Stable

end ViveProofs.Libraries.Resident
