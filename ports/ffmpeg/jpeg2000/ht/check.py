"""Compare the checked HT codeblock with the pinned FFmpeg implementation and ITU streams."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import os
import platform
import re
import shlex
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent


def run_stock_and_checked(sample, bitexact, output, executables):
    arguments = ["-v", "error", "-nostdin", "-threads", "1", "-c:v", "jpeg2000"]
    if bitexact:
        arguments += ["-flags", "+bitexact"]
    arguments += ["-i", sample, "-map", "0:v:0", "-threads", "1", "-c:v", "rawvideo",
                  "-fflags", "+bitexact", "-flags", "+bitexact", "-f", output, "-"]
    results = [subprocess.run([exe, *arguments], capture_output=True) for exe in executables]
    baseline, checked = results
    for attribute in ("returncode", "stdout", "stderr"):
        left, right = (getattr(result, attribute) for result in results)
        if attribute == "stderr":
            left, right = (re.sub(rb" @ 0x[0-9a-f]+", b" @ context", data) for data in (left, right))
        if left != right:
            raise RuntimeError(f"{sample.name} bitexact={bitexact} {output} differs in {attribute}: "
                               f"{str(left)[:240]} versus {str(right)[:240]}")
    return sample.name, bitexact, output, checked.returncode, (len(checked.stdout) if output == "rawvideo" else checked.stdout)


def qualify(source, build, link, out, samples, cc):
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as temporary:
        staging = Path(temporary)
        unit = Path("libavcodec/jpeg2000htdec.c")
        (staging / unit.parent).mkdir()
        shutil.copyfile(source / unit, staging / unit)
        subprocess.run(["git", "apply", "--include=" + str(unit), HERE / "ffmpeg.patch"],
                       cwd=staging, check=True,
                       env={**os.environ, "GIT_CEILING_DIRECTORIES": str(out)})
        flags = [cc, "-O2", "-I", build, "-I", source, "-I", source / "libavcodec", "-I", link,
                 "-DHAVE_AV_CONFIG_H=1", "-DCONFIG_LIBVIVE_J2K_HT=1"]
        archive = link / "libvive_j2k_ht.a"
        obj = staging / "ht.o"
        binary = out / "check"
        libs = ["-lm", "-pthread"]
        if platform.system() == "Darwin":
            libs += ["-framework", "CoreFoundation", "-framework", "CoreVideo", "-framework", "CoreMedia"]
        subprocess.run([*flags, "-Dff_jpeg2000_decode_htj2k=candidate_ht", "-c", staging / unit,
                        "-o", obj], check=True)
        subprocess.run([*flags, HERE / "check.c", obj, build / unit.with_suffix(".o"), archive,
                        build / "libavutil/libavutil.a", *libs, "-o", binary], check=True)
        direct = subprocess.check_output([binary], text=True).strip()
        receipt = {"host": platform.system() + " " + platform.machine(), "direct": direct}
        if samples:
            # Link one changed FFmpeg object into the ordinary stock CLI. The explicit
            # definition satisfies the registered decoder before libavcodec is searched.
            subprocess.run([*flags, "-c", staging / unit, "-o", obj], check=True)
            symbols = subprocess.check_output(["nm", "-u", obj], text=True)
            receipt["imports"] = sorted(re.findall(r"\b_?(vive_j2k_ht_\w+)", symbols))
            if len(receipt["imports"]) != 4:
                raise RuntimeError(f"missing checked roots in {obj}: {receipt['imports']}")
            cmd = subprocess.check_output(["make", "-n", "-W", "libavcodec/libavcodec.a",
                                           "V=1", "ffmpeg_g"], cwd=build, text=True)
            argv = shlex.split(next(line for line in cmd.splitlines() if " -o ffmpeg_g " in line))
            at = argv.index("-o")
            ffmpeg = out / "ffmpeg"
            argv[at:at+2] = ["-o", ffmpeg, obj, archive]
            subprocess.run(argv, cwd=build, check=True)
            files = sorted(p for p in (samples / "jpeg2000/itu-iso").rglob("*.j2k")
                           if "ht" in str(p.relative_to(samples)).lower())
            if not files:
                raise ValueError(f"No HT conformance files in {samples}")
            jobs = [(file, exact, form) for file in files for exact in (False, True)
                    for form in ("framecrc", "rawvideo")]
            with ThreadPoolExecutor() as workers:
                results = list(workers.map(lambda job: run_stock_and_checked(
                    *job, (build / "ffmpeg", ffmpeg)), jobs))
            ref = (source / "tests/ref/fate/jpeg2000dec-ds0_ht_01_b11").read_bytes()
            fate = next(data for name, exact, form, status, data in results
                        if name == "ds0_ht_01_b11.j2k" and exact and form == "framecrc")
            if fate != ref:
                raise RuntimeError(f"FATE reference differs: {fate!r} versus {ref!r}")
            receipt["files"] = len(files)
            receipt["comparisons"] = len(results)
            receipt["statuses"] = dict(Counter(status for _, _, _, status, _ in results))
            receipt["frame_rows"] = sum(sum(line.startswith(b"0,") for line in data.splitlines())
                                        for _, _, form, _, data in results if form == "framecrc")
            receipt["decoded_bytes_compared"] = sum(data for _, _, form, _, data in results if form == "rawvideo")
            receipt["reference"] = "jpeg2000dec-ds0_ht_01_b11"
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("source", "stock_build", "link", "out"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--samples", type=Path)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    qualify(args.source.resolve(), args.stock_build.resolve(), args.link.resolve(), args.out.resolve(),
            args.samples.resolve() if args.samples else None, args.cc)
