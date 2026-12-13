"""Replay the scoped import clients listed in README.md."""
from check import invoke as run_package, replay


def package(work, name, body, *deps, module=None):
    pkg = work / name
    pkg.mkdir(exist_ok=True)
    manifest = f'[package]\nlanguage="1"\nname="{name}"\nversion="1"\n[dependencies]\n'
    manifest += "".join(f'{dep}="../{dep}"\n' for dep in deps)
    if module:
        manifest += f'[[module]]\nname="{module}"\nsources=["lib.vive"]\n'
    (pkg / "vive.toml").write_text(manifest)
    (pkg / "lib.vive").write_text(body)
    return pkg


def invoke(pkg, action="check", *args, cache="cache", error=None):
    return run_package(pkg, pkg.parent / cache, action, *args, error=error)


if __name__ == "__main__":
    replay(__file__)
    print("Scoped aliases, missing calls and specialized policy edits passed.")
