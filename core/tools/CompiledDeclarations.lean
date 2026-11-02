import Vive.Core.Declarations.Projection

def main := Vive.Core.Declarations.command fun i => (Vive.JsonOutput.encode i).compress
