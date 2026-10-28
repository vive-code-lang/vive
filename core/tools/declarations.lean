import Vive.Values.Declarations

def main := Vive.Values.Declarations.command fun i => (Lean.toJson i).compress
