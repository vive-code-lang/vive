"""Compare the registered SOFAlizer against FFmpeg with measured KEMAR and CIPIC responses."""
import argparse
import math
import re
import struct
import subprocess
from pathlib import Path


def signal(count, channels):
    return b"".join(struct.pack("<f", math.sin((0.013 + ch * .027) * i) * .8 +
                                (0.75 if (i + 37*ch) % 257 == 0 else 0))
                    for i in range(count) for ch in range(channels))


def render(exe, data, setup, layout, mode, planar, options, dest):
    graph = (("aformat=sample_fmts=fltp," if planar else "aformat=sample_fmts=flt,") +
             f"asetnsamples=n=137:p=0,sofalizer=sofa={setup}:type={mode}:framesize=1024" + options)
    args = [exe, "-v", "warning", "-nostdin", "-filter_threads", "2", "-f", "f32le", "-ar", "44100",
            "-ch_layout", layout, "-i", "pipe:0", "-af", graph, "-c:a", "pcm_f32le", "-f", dest, "pipe:1"]
    return subprocess.run(args, input=data, capture_output=True)


def check(stock, selected, kemar, cipic, stored_delays):
    outputs = records = 0
    cases = [
        (kemar, "stereo", 2, False, ""),
        (kemar, "5.1", 6, True, ":gain=-5:lfegain=3:speakers=FL 42 7|FR 269 -5|99 72 0|FC 14"),
        (kemar, "quad", 4, False, ":interpolate=1:normalize=0:radius=1.2:rotation=-32.75:elevation=16.8:anglestep=.75:radstep=.05"),
        (kemar, "mono", 1, True, ":minphase=1:gain=25"),
        (cipic, "stereo", 2, True, ":normalize=0:speakers=0 0 30|1 94 -12"),
    ]
    for study, layout, channels, planar, opts in cases:
        data = signal(2053, channels)
        for mode in ("time", "freq"):
            for dest in ("f32le", "framecrc"):
                control, port = (render(exe,data,study,layout,mode,planar,opts,dest) for exe in (stock,selected))
                if control.returncode or port.returncode:
                    raise ValueError(f"{study.name} {layout=} {mode=} {opts}:\n{control.stderr.decode()}\n{port.stderr.decode()}")
                if not port.stdout or port.stdout != control.stdout:
                    at = next((i for i,(x,y) in enumerate(zip(port.stdout,control.stdout)) if x!=y),
                              min(len(port.stdout),len(control.stdout)))
                    raise ValueError(f"{study.name} {mode=} {layout=} {planar=} {opts} {dest}: byte {at}")
                stock_clips, port_clips = (re.findall(rb"(\d+ of \d+ samples clipped)",r.stderr) for r in (control,port))
                if stock_clips != port_clips:
                    raise ValueError(f"{study.name} {mode=} {opts}: clipping counters differ")
                if dest == "f32le" and len(port.stdout) != 2053*2*4:
                    raise ValueError(f"{study.name} {mode=}: incomplete stereo frames")
                if dest == "framecrc":
                    records += sum(line.startswith(b"0,") for line in port.stdout.splitlines())
                outputs += 1
    # This CIPIC variant stores integer delays 5..26. FFmpeg multiplies its
    # Data.Delay values by the stream rate. The impulse never reaches the
    # 2053-sample output, which independently checks delayed measurements.
    data = signal(2053, 2)
    delayed = [render(exe, data, stored_delays, "stereo", "time", True, ":normalize=0", "f32le")
               for exe in (stock, selected)]
    if any(r.returncode or r.stdout != bytes(2053 * 8) for r in delayed):
        raise ValueError("stored per-measurement delays did not produce the stock silent prefix")
    outputs += 1
    for study, layout, extra in ((kemar.with_name("no-such.sofa"), "stereo", ""),
                                 (kemar, "22.2", ""), (kemar, "stereo", ":radius=-1")):
        results = [render(exe,bytes(4096),study,layout,"freq",False,extra,"f32le") for exe in (stock,selected)]
        if not results[0].returncode or results[0].returncode != results[1].returncode or any(r.stdout for r in results):
            raise ValueError(f"{study.name} {layout} {extra}: different refusal")
    print(f"{outputs} identical registered outputs, {records} matching frames, 3 matching refusals")


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "selected", "kemar", "cipic", "stored_delays"):
        p.add_argument(arg,type=Path)
    a=p.parse_args()
    check(a.stock, a.selected, a.kemar, a.cipic, a.stored_delays)
