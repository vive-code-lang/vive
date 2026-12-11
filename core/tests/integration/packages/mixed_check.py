"""Replay the mixed implementation clients listed in README.md."""
import json
import subprocess

from check import ROOT, replay


def command(action, pkg, cache, *flags, error=None):
    run = subprocess.run([ROOT/'vive','package',action,pkg,'--cache',cache,*flags],capture_output=True,text=True)
    if error is not None:
        if run.returncode != 1 or error not in run.stderr:
            raise AssertionError((run.returncode,run.stderr,run.stdout))
        return
    if run.returncode:
        raise RuntimeError(run.stderr)
    return json.loads(run.stdout)


if __name__ == "__main__":
    replay(__file__)
    print('Both body languages, 12 Reference observations, 42 native observations, compiled imports, and refinement/trap diagnostics passed.')
