"""Rebuild one observed ffplay translation unit with its real link command."""
import shlex
import subprocess


def make_command(build, target, args, output):
    lines = subprocess.check_output(["make", "-n", "V=1", *args, target], cwd=build, text=True).splitlines()
    for line in reversed(lines):
        if " -o " not in line:
            continue
        words = shlex.split(line)
        if words[words.index("-o") + 1] == output:
            return words
    raise ValueError(f"no build command for {output} in {build}")


def observed_player(exe, work, rewrite):
    """Recompile only ffplay.c and relink the configured executable unchanged otherwise."""
    build = exe.resolve().parent
    src = (build / "src/fftools").resolve()
    text = rewrite((src / "ffplay.c").read_text())
    work.mkdir(parents=True, exist_ok=True)
    source, obj, binary = work / "ffplay.c", work / "ffplay.o", work / "ffplay"
    source.write_text(text)
    original = "fftools/ffplay.o"
    cmd = make_command(build, original, ["-B"], original)
    cmd = [str(source) if x.endswith("/fftools/ffplay.c") else
           str(obj) if x == original else str(work / "ffplay.d") if x == "fftools/ffplay.d" else x for x in cmd]
    subprocess.run([*cmd, "-iquote", src], cwd=build, check=True)
    cmd = make_command(build, "ffplay_g", ["-W", original], "ffplay_g")
    cmd = [str(binary) if x == "ffplay_g" else str(obj) if x == original else x for x in cmd]
    subprocess.run(cmd, cwd=build, check=True)
    return binary
