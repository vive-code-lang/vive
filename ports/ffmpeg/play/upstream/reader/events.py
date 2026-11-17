"""Exercise interactive seeks and pauses in an observed real FFplay."""
from pathlib import Path
import subprocess
import sys


def controls(arms, prefix, directory):
    play = Path(__file__).resolve().parents[2]
    sys.path.insert(0, str(play))
    from control_check import observe
    from check import samples, wave_file
    shim = directory / ("capture.dylib" if sys.platform == "darwin" else "capture.so")
    flags = ["cc", "-shared", "-fPIC", "-O2", "-I", prefix / "include/SDL2", play / "capture.c",
             "-L", prefix / "lib", "-lSDL2", "-Wl,-rpath," + str(prefix / "lib"), "-o", shim]
    if sys.platform != "darwin": flags.append("-ldl")
    subprocess.run(flags, check=True)
    raw, _ = samples(8000, 1, 192000, 2)
    media = directory / "interactive.wav"
    media.write_bytes(wave_file(8000, 1, 2, raw))
    rows = {}
    for label, exe in arms.items():
        log = directory / (label + "-events.packets")
        log.unlink(missing_ok=True)
        run, audio, ledger = observe(exe, prefix, shim, directory / ("events-" + label),
                    ["-nostats", "-v", "error", "-showmode", "waves", "-f", "wav", media],
                    events="260:p,650:p,900:r,1250:l,1600:q", extra={"VIVE_FFPLAY_PACKETS": str(log)})
        events = [int(line.split()[1]) for line in ledger if line.startswith("event ")]
        assert run.returncode == 0 and len(events) == 5 and any(audio)
        paused, resumed = [], []
        for line in ledger:
            if not line.startswith("callback "): continue
            _, n, at, _, width = line.split()
            n, at, width = int(n), int(at), int(width)
            block = audio[(n-1)*width:n*width]
            if events[0]+90000 < at < events[1]-20000: paused.append(any(block))
            if events[1]+90000 < at < events[2]: resumed.append(any(block))
        assert paused and not any(paused) and any(resumed)
        origins = {}
        for row in log.read_text().splitlines():
            kind, _, pts, _, _, size, _, _, serial = row.split()
            if kind == "a" and int(size): origins.setdefault(int(serial), int(pts))
        starts = list(origins.values())
        assert len(starts) == 3 and starts[0] == 0 and 72000 < starts[1] < 96000 and starts[2] < 16000, starts
        rows[label] = dict(origins_by_serial=origins, silent_paused_callbacks=len(paused),
                           resumed_audio=True, events=len(events), exit=run.returncode)
    return rows
