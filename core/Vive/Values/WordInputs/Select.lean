import Vive.Values.ScalarInputs.Preservation

namespace Vive.Values.WordInputs

def select (proc : CheckedProc) : List Nat :=
  proc.decl.args.zipIdx.filterMap fun (s,i) =>
    if s.live && s.ty == .word && proc.code.all (ScalarInputs.keeps i) then some i else none

end Vive.Values.WordInputs
