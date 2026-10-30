import Vive.Values.ScalarInputs.Forwarding

namespace Vive.Values.ScalarInputs

/-- A call can keep this actual in its caller. Local footprints also cover shared descriptors. -/
def retainsFormal (p : Checked) (callee : CheckedProc) (i : Nat) : Bool :=
  ((!callee.decl.isMethod && (specializations p callee.decl.name).isEmpty) && callee.code.all (keeps i)) ||
    (eligible callee i && preserves p callee i)

end Vive.Values.ScalarInputs
