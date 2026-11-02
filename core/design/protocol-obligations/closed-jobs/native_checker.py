"""Issue the native Lean finite-job decision program used by the design experiment."""

MODELS = ("Resource", "Concurrent", "Transfer")
COMPARISON_MODULES = ("ClosedJobs", "Reduced", "Cached", "Screen")


def build_screen(core, design, directory, lean, env, run, design_modules=COMPARISON_MODULES):
    """Use the design producer's module order, object flags and native link."""
    toolchain = lean.resolve().parent
    (directory / "Vive").mkdir(exist_ok=True)
    modules = [(name, core, core / "Vive" / f"{name}.lean", directory / "Vive") for name in MODELS]
    modules += [(name, design, design / f"{name}.lean", directory) for name in design_modules]
    proof = []
    objects = []
    for name, root, source, olean_dir in modules:
        c_file = directory / f"{name}.c"
        obj = directory / f"{name}.o"
        proof.append(run(f"proof/{name}", [lean, "-R", root, "-o", olean_dir / f"{name}.olean",
                                           "-c", c_file, source], env))
        run(f"object/{name}", [toolchain / "leanc", "-O3", "-DNDEBUG", "-c", c_file, "-o", obj], env)
        objects.append(obj)
    binary = directory / "closed-screen"
    run("link", [toolchain / "leanc", "-O3", *objects, "-o", binary], env)
    return binary, "".join(proof)

