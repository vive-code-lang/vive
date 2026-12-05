-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Issued.Product
import ViveProofs.Packages.Loader.Product

namespace ViveProofs.Packages.Codec.Issued
open Vive.Core

open Vive.Compiler.Package (admitSources invokeReference)
open Diagnostics.Editor (Returned)

/-- The public IO loader obtains the local image from this source
    admission, including overlays, refinement rules and previous rows. -/
theorem offered (ran : Returned (admitSources r deps old overlay) s a t) :
    Select.Offered a.product.image := published (Loader.admitted_product ran)

theorem loaded_selection (files : Serialized deps) (ran : Returned (admitSources r deps old overlay) s a t)
    (roots : List String) :
    (reopen (a.product.image :: deps) >>= fun units => Select.plan units roots) =
      (Select.plan (a.product.image :: deps) roots).map Select.selected :=
  selection files (Loader.admitted_product ran) roots

theorem loaded_reference (files : Serialized deps) (ran : Returned (admitSources r deps old overlay) s a t)
    (root : String) :
    (reopen (a.product.image :: deps) >>= fun units => invokeReference units root ins ranges fuel bytes) =
      invokeReference (a.product.image :: deps) root ins ranges fuel bytes :=
  reference files (Loader.admitted_product ran) root

end ViveProofs.Packages.Codec.Issued
