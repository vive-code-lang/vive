-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace Vive.Core

/-- Find the first named declaration in source order. The concrete name projection
    specializes into the list walk. -/
@[inline] def findDecl? (decls : List α) (nameOf : α → String) (name : String) : Option α :=
  decls.findM? (m := Id) fun decl => nameOf decl == name

theorem findDecl?_eq (xs : List α) (name : α → String) (n : String) :
    findDecl? xs name n = xs.find? (fun x => name x == n) :=
  List.findM?_id _ _

end Vive.Core
