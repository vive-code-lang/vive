"""Build checked low-delay CELP decoders and their shared DSP workers."""
from dataclasses import dataclass
import os
from pathlib import Path
from shutil import copyfile
import subprocess

from avutil.local_exports import archive_exports, embed_exports
from bsf import annexb_build
from celp.build import build_pole_probe
from upstream.build import prepare


@dataclass(frozen=True)
class Caller:
    unit: str
    adapter: str
    control: tuple
    imports: tuple = ()


@dataclass(frozen=True)
class SpeechDecoder:
    directory: Path
    flags: tuple
    callers: tuple
    workers: tuple

    def library(self, link, compiler, cc, runtime, *, cflags=(), local_exports=False):
        name = self.directory.name
        header = name + "_exports.h"
        link.mkdir(parents=True, exist_ok=True)
        copyfile(self.directory / header, link / header)
        build_pole_probe(link, compiler, cc, runtime, cflags)
        for caller in self.callers:
            adapter = caller.adapter + "_adapter.h"
            copyfile(self.directory / adapter, link / adapter)
            if local_exports:
                # Keep floating workers' native calling boundary under every
                # rounding mode. Control may inline into the registered caller.
                macro = "VIVE_" + caller.adapter.upper() + "_LOCAL"
                embed_exports(link / adapter, compiler, runtime, macro, header, (caller.control,))

        # Keep the scalar product's run-time length and its float_dsp flags.
        # A specialized five-element reduction can change codebook energies.
        dsp = Path(__file__).resolve().parents[1] / "avutil/float_dsp"
        dot = dsp / "dot.vive"
        roots = (*(c.control for c in self.callers), *self.workers)
        groups = (*roots, (dot, ("dsp_dot_bits",), (dot,)))
        options = {fn: ("-O3", "-fno-signed-zeros", *cflags)
                   for _, names, _ in roots for fn in names}
        options["dsp_dot_bits"] = tuple(cflags)
        return archive_exports(link, compiler, runtime, cc, header, "libvive_" + name + ".a", groups,
                               flags=("-fno-math-errno",), root_flags=options,
                               asm_modules={dot: (dot, dsp / "arm.vive", dsp / "rvv.vive")})

    def registered(self, args):
        out = args.out.resolve()
        if args.mode == "vive":
            out.mkdir(parents=True, exist_ok=True)
            source = out / "src-vive"
            prepare(source, args.archive.resolve())
            patch = Path(__file__).with_name("schedule.patch")
            env = os.environ | {"GIT_CEILING_DIRECTORIES": str(out)}
            if subprocess.run(["git", "apply", "--check", "--reverse", patch], cwd=source, env=env,
                              capture_output=True).returncode:
                subprocess.run(["git", "apply", patch], cwd=source, env=env, check=True)
            # FFmpeg links by library name. Rebuild the consumer after an
            # arithmetic change so the programs pick up the new archive.
            for caller in self.callers:
                (source / (caller.unit + ".c")).touch()

        def build(link, core, native, cc, flags, local):
            return self.library(link, native, cc, core / "runtime", cflags=flags, local_exports=local)

        annexb_build.registered(args, self.directory, self.flags, build, version3=False)
        if args.mode == "vive":
            for caller in self.callers:
                obj = out / "vive" / (caller.unit + ".o")
                symbols = subprocess.check_output(["nm", "-u", obj], text=True)
                found = {s.split()[-1].lstrip("_") for s in symbols.splitlines() if s.split()}
                control = caller.control[1]
                observe = {"vive_" + name for name in (*control, *caller.imports)}
                required = caller.imports if args.local_exports else (*control, *caller.imports)
                if (found & observe) != {"vive_" + name for name in required}:
                    raise ValueError(f"unexpected checked imports in {obj}: {sorted(found & observe)}")
