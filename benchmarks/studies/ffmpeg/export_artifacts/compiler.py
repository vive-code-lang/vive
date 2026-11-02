"""Build the requested tools from a staged Core source tree."""
import os
from pathlib import Path
import platform
import subprocess
import sys


def tools(source, lake, targets):
    core = source / "core"
    binaries = core / ".lake/build/bin"
    missing = [name for name in targets if not (binaries / name).is_file()]
    if missing:
        env = os.environ.copy()
        if sys.platform == "darwin":
            prefix = Path(subprocess.check_output(
                [lake, "env", "lean", "--print-prefix"], cwd=core, text=True,
            ).strip())
            env.setdefault("LEAN_CC", "/usr/bin/clang")
            env.setdefault("MACOSX_DEPLOYMENT_TARGET", platform.mac_ver()[0].split(".")[0] + ".0")
            libraries = [str(prefix / "lib/lean"), str(prefix / "lib")]
            if env.get("LIBRARY_PATH"):
                libraries.append(env["LIBRARY_PATH"])
            env["LIBRARY_PATH"] = os.pathsep.join(libraries)
        subprocess.run([lake, "build", *missing], cwd=core, env=env, stdout=sys.stderr, check=True)
    return binaries
