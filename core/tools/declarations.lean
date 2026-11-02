import Vive.Core.Declarations

def main := Vive.Core.Declarations.command fun i => (Lean.toJson i).compress
