"""Run a private fftools fixture against untouched and checked builds of the same command."""
from difflib import unified_diff
from pathlib import Path
import subprocess
import tempfile

from qualify import compile_command


def _compile(stock, unit, source, dest, flags):
    original = "src/fftools/" + unit + ".c"
    command = compile_command(stock, original, "fftools/" + unit + ".o")
    command[command.index(original)] = str(source)
    command[1:1] = flags
    for flag, path in (("-o", dest), ("-MT", dest), ("-MF", dest.with_suffix(".d"))):
        command[command.index(flag) + 1] = str(path)
    subprocess.run(command, cwd=stock, check=True)


def compare_fixture(stock, candidate, unit, fixture, *, args=(), include_dirs=()):
    """The fixture includes FFTOOLS_FIXTURE_UNIT, defines main, and prints its observations."""
    stock, candidate, fixture = (Path(path).resolve() for path in (stock, candidate, fixture))
    upstream = (stock / "src/fftools").resolve()
    observations = []
    with tempfile.TemporaryDirectory(prefix=Path(unit).name + "-fixture-") as folder:
        out = Path(folder)
        declaration = out / "entry.h"
        declaration.write_text("int original_command_main(int, char **);\n")
        for checked in (False, True):
            include = ["-I" + str(Path(path).resolve()) for path in include_dirs]
            include.append("-I" + str(upstream))
            link = compile_command(stock, "libavformat/libavformat.a", "ffmpeg_g")
            source = upstream / (unit + ".c")
            main = upstream / "ffmpeg.c"
            if checked:
                source = candidate / "source/fftools" / (unit + ".c")
                changed_main = candidate / "source/fftools/ffmpeg.c"
                if changed_main.exists():
                    main = changed_main
                include[:0] = ["-I" + str(candidate / "source"), "-I" + str(candidate / "link")]
                for i, item in enumerate(link):
                    if item.startswith("fftools/") and item.endswith(".o") and (candidate / item).exists():
                        link[i] = str(candidate / item)
                last = max(i for i, item in enumerate(link) if item.endswith(".o")) + 1
                link[last:last] = sorted(str(a) for a in (candidate / "link").glob("libvive*.a"))
            if unit != "ffmpeg":
                _compile(stock, "ffmpeg", main, out / "main.o",
                         [*include, "-include", str(declaration), "-Dmain=original_command_main"])
            _compile(stock, unit, fixture, out / "fixture.o", [*include, f'-DFFTOOLS_FIXTURE_UNIT="{source}"'])
            for i, item in enumerate(link):
                if item.endswith("fftools/" + unit + ".o"):
                    link[i] = str(out / "fixture.o")
                elif item.endswith("fftools/ffmpeg.o"):
                    link[i] = str(out / "main.o")
            exe = out / ("checked" if checked else "stock")
            link[link.index("-o") + 1] = str(exe)
            subprocess.run(link, cwd=stock, check=True)
            run = subprocess.run([exe, *args], capture_output=True)
            if run.returncode:
                raise RuntimeError((exe.name, run.returncode, run.stderr.decode(errors="replace")))
            observations.append((run.stdout, run.stderr))
        (stock_output, stock_err), (checked_output, checked_err) = observations
        if stock_err != checked_err:
            raise AssertionError((stock_err, checked_err))
        if stock_output != checked_output:
            stock_lines = stock_output.decode(errors="replace").splitlines(keepends=True)
            checked_lines = checked_output.decode(errors="replace").splitlines(keepends=True)
            raise AssertionError("".join(unified_diff(stock_lines, checked_lines, "stock", "checked")))
        return stock_output
