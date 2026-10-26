"""Build FFmpeg with the additive disc framing patch and registered payloads."""
import argparse
import importlib.util
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
DISC = HERE.parent
spec = importlib.util.spec_from_file_location("disc_payload_build", DISC / "build.py")
payload = importlib.util.module_from_spec(spec)
spec.loader.exec_module(payload)
EXPORTS = ("dvd_header", "dvd_config", "dvd_send", "dvd_receive", "dvd_preserve", "bd_header", "bd_config", "bd_send")


def library(link, core, cc, native=None):
    native = Path(native) if native is not None else core / ".lake/build/bin/nativeC"
    objects = []
    for name in EXPORTS:
        c, obj = link / (name + ".c"), link / (name + ".o")
        with c.open("w") as out:
            subprocess.run([native, "export", HERE / "framing.vive", name, "vive_" + name],
                           cwd=core, check=True, stdout=out)
        subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-I", core / "runtime", "-c", c, "-o", obj], check=True)
        objects.append(obj)
    archive = link / "libvive_disc_framing.a"
    subprocess.run(["ar", "rcs", archive, *objects], check=True)
    return archive


def build(args):
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    src, target, link = out / "src-vive", out / "vive", out / "link"
    payload.prepare(src, args.archive.resolve())
    target.mkdir(exist_ok=True)
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(out))
    framing_patch, payload_patch = HERE / "disc-framing.patch", DISC / "disc-pcm.patch"
    def applied(patch):
        return subprocess.run(["git", "apply", "--reverse", "--check", patch], cwd=src, env=env,
                              capture_output=True).returncode == 0
    if not applied(framing_patch):
        if not applied(payload_patch):
            subprocess.run(["git", "apply", payload_patch], cwd=src, env=env, check=True)
        subprocess.run(["git", "apply", framing_patch], cwd=src, env=env, check=True)
    payload.library(link, args.core.resolve(), args.cc)
    library(link, args.core.resolve(), args.cc)
    flags = ["--disable-everything", "--disable-programs", "--disable-autodetect", "--disable-doc", "--disable-debug",
             "--disable-network", "--enable-decoder=pcm_dvd,pcm_bluray", "--enable-encoder=pcm_dvd,pcm_bluray",
             "--enable-version3", "--enable-libvive-disc-pcm", "--enable-libvive-disc-framing", "--cc=" + args.cc,
             "--extra-cflags=-I" + str(DISC) + " -I" + str(HERE), "--extra-ldflags=-L" + str(link)]
    subprocess.run([src / "configure", *flags], cwd=target, env=env, check=True)
    subprocess.run(["make", f"-j{args.jobs}", "libavcodec/libavcodec.a", "libavutil/libavutil.a"],
                   cwd=target, env=env, check=True)
    return target


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--mode", choices=("stock", "vive", "both"), default="both")
    ap.add_argument("--out", type=Path, default=payload.CACHE / "disc-framing")
    ap.add_argument("--archive", type=Path, default=payload.CACHE / "n8.1.1.tar.gz")
    ap.add_argument("--core", type=Path, default=payload.CORE)
    ap.add_argument("--cc", default=os.environ.get("CC", "cc"))
    ap.add_argument("-j", "--jobs", type=int, default=4)
    args = ap.parse_args()
    for mode in ("stock", "vive") if args.mode == "both" else (args.mode,):
        target = payload.build(args, "stock") if mode == "stock" else build(args)
        print(payload.client(target, args.cc))
        if mode == "vive":
            print(payload.client(target, args.cc, reject=True))
