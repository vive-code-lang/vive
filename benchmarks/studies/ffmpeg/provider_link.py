"""Relink an FFmpeg executable with one replacement provider archive."""
import shlex
import shutil
import subprocess


def relink_provider(sdk, library, executable, *, log=None):
    target = executable.name + '_g'
    commands = subprocess.check_output(['make', '-snW', 'libavformat/libavformat.a', 'V=1', target],
                                       cwd=sdk, text=True)
    link, = [shlex.split(line) for line in commands.splitlines() if f' -o {target} ' in line]
    unstripped = executable.with_name(target)
    link[link.index('-o') + 1] = str(unstripped)
    link[link.index('-l' + library.stem.removeprefix('lib'))] = str(library)
    if log is not None:
        print(shlex.join(link), file=log, flush=True)
    subprocess.run(link, cwd=sdk, stdout=log, stderr=subprocess.STDOUT if log is not None else None,
                   check=True)
    shutil.copyfile(unstripped, executable)
    subprocess.run(['strip', executable], check=True)
    executable.chmod(0o755)
    return executable
