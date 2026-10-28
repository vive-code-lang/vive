import Vive.Values.Declarations.Projection

def main := Vive.Values.Declarations.command fun i => (Vive.JsonOutput.encode i).compress
