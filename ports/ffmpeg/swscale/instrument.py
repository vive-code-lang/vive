"""Compile the scaler's utils.c with a test allocator or filter callback."""
from functools import cache
import subprocess

from swscale.input.check import float_depth_control


def interpose_utils(build, link, cc, target, header):
    src = (build / "src").resolve()
    includes = ["-I", build, "-I", src, *(["-I", link] if link else [])]
    subprocess.run([cc, "-std=c17", "-O3", "-fPIC", "-fwrapv", "-DHAVE_AV_CONFIG_H",
                    "-D_GNU_SOURCE", "-D_DARWIN_C_SOURCE", "-DPIC", *includes, "-include", header,
                    "-c", src / "libswscale/utils.c", "-o", target], check=True)


def public_runs(stock, vive, stock_build, cc, tmp, source):
    """Replay source groups independently so a stock YAF32 assertion retains its own control."""
    @cache
    def repaired():
        return float_depth_control(stock_build,tmp,cc,source)

    for cpu in ("0","1"):
        for group in ("ordinary","yaf32le","yaf32be"):
            args = [cpu,group]
            ref = subprocess.run([stock,*args],cwd=tmp,capture_output=True)
            if ref.returncode:
                if not (cpu=="1" and group.startswith("yaf32") and b"Assertion c->srcBpc == 16" in ref.stderr):
                    raise RuntimeError(f"stock {group} dispatch {cpu} returned {ref.returncode}: {ref.stderr.decode()}")
                expected = subprocess.check_output([repaired(),*args],cwd=tmp)
                print(f"stock {group} dispatch {cpu} returned {ref.returncode} at its working-depth assertion; using stock plus float-depth.patch")
            else:
                expected = ref.stdout
            actual = subprocess.check_output([vive,*args],cwd=tmp)
            yield cpu, group, expected.splitlines(), actual.splitlines()
