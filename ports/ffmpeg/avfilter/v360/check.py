"""Compare real decoded pictures through the original v360 filter registration."""
import argparse
import json
from pathlib import Path
import subprocess

PROJECTIONS = ("e", "c3x2", "c6x1", "eac", "flat", "dfisheye", "barrel", "c1x6", "sg",
               "mercator", "ball", "hammer", "sinusoidal", "fisheye", "pannini", "cylindrical",
               "perspective", "tetrahedron", "barrelsplit", "tsp", "he", "equisolid", "og",
               "octahedron", "cylindricalea")
INTERPOLATION = ("near", "linear", "lagrange9", "cubic", "lanczos", "spline16", "gaussian", "mitchell")


def decoded(exe, clip, fmt):
    command = [exe, "-v", "error", "-threads", "1", "-i", clip, "-an", "-frames:v", "3",
               "-vf", "scale=96:64", "-pix_fmt", fmt, "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
    return subprocess.run(command, check=True, stdout=subprocess.PIPE).stdout


def cases():
    for i, proj in enumerate(PROJECTIONS):
        yield ("yuv420p", f"v360=e:{proj}:{INTERPOLATION[i % 8]}:w=96:h=64:yaw=11:pitch=-7", "rawvideo", True)
        if proj != "perspective":
            yield ("yuv420p", f"v360={proj}:e:{INTERPOLATION[(i + 2) % 8]}:w=96:h=64:yaw=-19:roll=12", "framecrc", True)
    for i, src in enumerate(PROJECTIONS):
        if src != "perspective":
            target = PROJECTIONS[(7 * i + 4) % len(PROJECTIONS)]
            yield ("yuv420p", f"v360={src}:{target}:linear:rorder=RYP:yaw=17:pitch=-11:roll=31", "framecrc", True)
    for src in ("dfisheye", "barrel", "barrelsplit", "tsp"):
        for dest in ("dfisheye", "barrel", "barrelsplit", "tsp"):
            opts = "w=73:h=51:yaw=-37:pitch=13:roll=29:rorder=pry:fin_pad=2:fout_pad=1"
            yield ("yuva444p10le", f"scale=85:63,v360={src}:{dest}:cubic:{opts}:alpha_mask=1", "rawvideo", True)
    for opts in ("output=flat:w=73:h_fov=93:v_fov=67", "output=flat:h=51:h_fov=93:v_fov=67",
                 "d_fov=231:id_fov=194:output=og:input=equisolid",
                 "d_fov=260:id_fov=79:output=sg:input=flat", "rorder=Yx:out_trans=1:in_trans=1",
                 "h_offset=.13:v_offset=-.11:h_flip=1:v_flip=1:d_flip=1:ih_flip=1:iv_flip=1"):
        yield ("yuv420p", "v360=" + opts, "framecrc", True)
    for fmt in ("yuv420p", "yuva444p10le", "gray16le"):
        for interp in INTERPOLATION:
            opts = "input=e:output=flat:ih_flip=1:h_fov=92:v_fov=70:w=79:h=51:yaw=7:roll=-3"
            yield (fmt, f"vflip,v360={opts}:interp={interp}:alpha_mask={int(fmt.startswith('yuva'))}", "rawvideo", True)
    cube_modes = ("c3x2", "c1x6", "c6x1", "eac")
    for i, source in enumerate(cube_modes):
        for j, target in enumerate(cube_modes):
            opts = "w=83:h=57:in_forder=frblud:out_forder=bdrlfu:in_frot=031203:out_frot=312013"
            pad = "fin_pad=1:fout_pad=2" if (i+j) % 2 else "in_pad=.045:out_pad=.075"
            yield ("yuv420p", f"v360={source}:{target}:lanczos:{opts}:{pad}:yaw=42.5:pitch=-11.25", "rawvideo", True)
    for opts in ("in_stereo=tb:out_stereo=sbs", "in_stereo=sbs:out_stereo=tb", "in_trans=1:out_trans=1",
                 "in_pad=.06:out_pad=.035:in_frot=123012:out_frot=321032:out_forder=bfudlr",
                 "fin_pad=2:fout_pad=1:d_fov=99:id_fov=179"):
        yield ("yuv420p", "v360=c3x2:eac:cubic:w=96:h=64:" + opts, "framecrc", True)
    yield ("yuv420p", "sendcmd=c='0.04 v360@v yaw 37;0.08 v360@v pitch 9',v360@v=e:flat:w=96:h=64", "rawvideo", True)
    for opts in ("input=999", "output=999", "w=16", "interp=invalid", "input=16",
                 "in_forder=rrrrrz:input=c3x2", "input=c3x2:in_frot=0", "output=c3x2:out_frot=8",
                 "output=c3x2:out_forder=rlud"):
        yield ("yuv420p", "v360=" + opts, "rawvideo", False)


def check(stock, selected, decode, clip, report):
    media = {}
    records = []
    for fmt, graph, mux, valid in cases():
        if fmt not in media:
            media[fmt] = decoded(decode, clip, fmt)
        args = ["-v", "error", "-filter_threads", "3", "-f", "rawvideo", "-pixel_format", fmt,
                "-video_size", "96x64", "-framerate", "25", "-i", "pipe:0", "-vf", graph,
                "-pix_fmt", fmt, "-c:v", "rawvideo", "-f", mux, "pipe:1"]
        a, b = (subprocess.run([exe, *args], input=media[fmt], capture_output=True) for exe in (stock, selected))
        record = dict(format=fmt, filter=graph, mux=mux, stock=a.returncode, selected=b.returncode,
                      matched=a.stdout == b.stdout, output_bytes=len(a.stdout))
        records.append(record)
        if (a.returncode != b.returncode or (a.returncode == 0) != valid or a.stdout != b.stdout
                or (valid and not a.stdout) or (not valid and a.stdout)):
            pos = next((i for i, (x, y) in enumerate(zip(a.stdout, b.stdout)) if x != y), None)
            if report:
                report.write_text(json.dumps(records, indent=2) + "\n")
            raise ValueError(f"{record}, first different byte {pos}, stock {a.stderr[-350:]!r}, selected {b.stderr[-350:]!r}")
    if report:
        report.write_text(json.dumps(records, indent=2) + "\n")
    print(f"{sum(c[3] for c in cases())} matching raw video/framecrc streams and "
          f"{sum(not c[3] for c in cases())} matching refusals from {clip.name}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("stock", type=Path)
    ap.add_argument("selected", type=Path)
    ap.add_argument("clip", type=Path)
    ap.add_argument("--decode", type=Path, help="full stock FFmpeg used only to decode the source pictures")
    ap.add_argument("--report", type=Path)
    opts = ap.parse_args()
    check(opts.stock, opts.selected, opts.decode or opts.stock, opts.clip, opts.report)
