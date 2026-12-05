-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CLayout.Types
import Vive.Core.IR.Object

/-! Host entries and method tables use the same C handles and C++ owners. -/
namespace Vive.Core.Native.HostABI

def cppSpans := "#if defined(VIVE_CPP_SPANS) && defined(__cplusplus) && __cplusplus >= 202002L"

def wrappedDeclarations (aliases : List String) : String :=
  cppSpans ++ "\n" ++
   "extern \"C++\" {\n#include \"vive_borrowed.h\"\n" ++ String.intercalate "\n" aliases ++ "\n}\n#endif"

def isState (ty : Ty) := Foreign.isStore ty.referent

namespace Snapshot

def label (t : Ty) := Naming.exposed (Naming.typeLabel t)
def carrier (t : Ty) (owned : Bool) :=
  (if owned then "vv_owned_" else "vv_snapshot_") ++ label t

def cppType (t : Ty) (owned : Bool) :=
  let kind := if owned then "value_owner" else "snapshot"
  s!"::vive::{kind}<{carrier t owned}>"

def aliasDecl (t : Ty) (owned : Bool) := s!"using vv_val_{label t} = {cppType t owned};"

def loan (t : Ty) := "vv_loan_" ++ label t

def state (l : Layout) (t : Ty) (owned : Bool) : String :=
  let name := carrier t owned
  let live := if owned then s!"void (*drop)({l.ctype t} *);" else "uint8_t ready;"
  let tag := if owned then name ++ " " else ""
  let key := "VV_DECL_" ++ name
  let helper := if owned then [s!"VV_OWNER_LOAN({loan t}, {name}, {l.ctype t})"] else []
  String.intercalate "\n" <| [
    "#ifndef " ++ key, "#define " ++ key,
    "typedef struct " ++ tag ++ "{ " ++ l.ctype t ++ " value; " ++ live ++ " } " ++ name ++ ";"] ++
    helper ++ ["#endif",""]

end Snapshot

private def stateName (ty : Ty) :=
  if ty.referent matches .buf _ then "vv_buffer" else "vv_slot"

def stateCarrier (ty : Ty) := stateName ty ++ "_state"
def stateLoan (ty : Ty) := stateName ty ++ "_loan"

/-- Only unrestricted C objects may be edited through a host span.
    All other buffer residents stay behind the typed storage handle. -/
def exposedElement (records : List Record) (elem : Ty) : Bool :=
  (ObjectShape.ofType records elem).toOption.any ObjectShape.plain

def bufferLabel (elem : Ty) := Naming.exposed (Naming.typeLabel elem)

def bufferOwner (elem : Ty) (visible : Bool) :=
  if visible then s!"::vive::buffer<{objectName elem}>" else "vv_buf_" ++ bufferLabel elem

def opaqueAlias (elem : Ty) : String :=
  let tag := bufferLabel elem
  s!"using vv_buf_{tag} = ::vive::opaque_buffer<struct vv_resident_{tag}>;"

def transferName (ty : Ty) : String :=
  match ty with
  | .buf e | .slots e => stateName ty ++ "_take_" ++ bufferLabel e
  | t => "vv_take_" ++ Snapshot.label t

/-- The C carrier ties a live value and its disposer to one C++ owner type. -/
def transferDeclaration (records : List Record) (l : Layout) (ty : Ty) : String :=
  let name := transferName ty
  let (base,decl,owner) : String × List String × String := match ty with
    | .buf e =>
      let visible := exposedElement records e
      let aliases := if visible then [] else ["#ifdef __cplusplus",opaqueAlias e,"#endif"]
      ("vv_buffer",aliases,bufferOwner e visible)
    | .slots _ => ("vv_slots",[],"::vive::slot_state")
    | t => (l.ctype t, [Snapshot.state l t true, wrappedDeclarations [Snapshot.aliasDecl t true]],
            Snapshot.cppType t true)
  let guard_ := "VV_DEFINED_" ++ name
  String.intercalate "\n" <| ["#ifndef " ++ guard_,"#define " ++ guard_, "#include \"vive_core.h\""] ++
    [wrappedDeclarations []] ++ decl ++ ["struct " ++ name ++ " {",
      "  " ++ base ++ " *store;", "  void (*drop)(" ++ base ++ " *);",
      "#ifdef __cplusplus","  using owner_type = " ++ owner ++ ";","#endif","};","#endif"]

end Vive.Core.Native.HostABI
