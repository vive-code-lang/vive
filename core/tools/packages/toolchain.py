"""Select the C toolchain and build target-specific native package products."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys

from ..native_build_inputs import LinkerInputs, compiler_environment, driver_inputs, linker_environment, read_dependencies
from .cache import file_stamps, files_current, metadata_key, stamp
from .compiler import execute
from .manifest import SDK_ROOT, STDLIB, encode

RUNTIME = SDK_ROOT / "runtime"
# A worker can occupy different positions in different archives. Do not embed
# its temporary unit number in the object file.
GENERATED_INPUT = ("-x", "c", "-")
NATIVE_SOURCES = (".c", ".C", ".cc", ".cpp", ".cxx", ".m", ".mm", ".S")


def apple_target(target):
    return ("apple" in target or "darwin" in target) if target else sys.platform == "darwin"


def dylib_flags(path, flags):
    # The linker otherwise records the temporary staging path in LC_ID_DYLIB.
    overrides = {"-install_name", "-dylib_install_name"}
    if any(overrides.intersection(flag.split(",")) for flag in flags):
        return flags
    return ["-Xlinker", "-install_name", "-Xlinker", "@rpath/" + path.name, *flags]


def dsym_files(directory, name):
    return {"dsym-info": directory / "Contents/Info.plist", "dwarf": directory / "Contents/Resources/DWARF" / name}


def boot_session():
    try:
        if sys.platform == "linux":
            return Path("/proc/sys/kernel/random/boot_id").read_text().strip()
        if sys.platform == "darwin":
            return subprocess.check_output(
                ["/usr/sbin/sysctl", "-n", "kern.bootsessionuuid"], text=True).strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def driver_options(flags):
    options, responses = driver_inputs(flags, Path.cwd())
    if responses is None:
        # An unreadable response may have nested inputs. Let the driver run.
        return options, [flags, os.urandom(16).hex()]
    key = [flags, file_stamps(responses)] if responses else flags
    return options, key


def forced_headers(session, cc, flags, key):
    """Ask the preprocessor which files it includes before reading generated C."""
    headers = session.store.json("forced-headers", key)
    if headers is None or not files_current(headers):
        depfile = session.work / "forced.d"
        execute([cc, *flags, "-M", "-MF", depfile, "-MT", "unit", *GENERATED_INPUT], stdin=subprocess.DEVNULL)
        headers = file_stamps(read_dependencies(depfile))
        session.store.save("forced-headers", key, encode(headers))
    return headers


def runtime_sources(project, program, exports):
    root = project.packages[-1]
    sources = {Path(name).name: [] for name in ("os", "sync", "owned_channel", "native/host_storage")
               if f"std@1/{name}.vive" in root.trusted}
    if program:
        name = exports.roots[0]["name"]
        signature = project.index(root).get("proc/" + name)
        if not signature:
            raise ValueError(f"unknown public program entry {program!r}")
        formals = signature[0]["args"]
        if (any(slot["live"] or slot["ty"] != "word" for slot in formals)
                or len(formals) > 1 or len(signature[0]["yes"]) != len(formals)):
            raise ValueError(f"{program}: a program takes no inputs and returns at most one word")
        sources["program"] = (["-DVV_STATUS"] if formals else []) + (["-DVV_OS"] if "os" in sources else [])
    return sources


class Toolchain:
    def __init__(self, args, packages, session):
        root = packages[-1]
        self.args = args
        link_options, self.link_key = driver_options(args.ldflag)
        self.link_sources = {str(Path(s)) for s in link_options | set(map(str, args.provider_object))
                             if not s.startswith("-") and s.endswith(NATIVE_SOURCES)}
        if args.kind != "static" and (paths := linker_environment()):
            self.link_key = [self.link_key, paths]
        self.linux = "linux" in args.target if args.target else sys.platform == "linux"
        self.darwin = apple_target(args.target)
        self.link_inputs = None
        if args.kind != "static" and (args.ldflag or args.provider_object) and (self.linux or self.darwin):
            self.link_inputs = LinkerInputs(darwin=self.darwin)
        self.headers = root.headers
        # The same include can resolve to different providers after a checkout moves.
        self.quote_dir = str(root.path.parent) if root.headers else None
        self.sdk_headers = [path for pkg in packages if pkg.sdk and pkg.path != STDLIB
                            for path in pkg.path.parent.rglob("*.h")]
        located = args.debug_info or any(f.startswith("-g") for f in args.cflag)
        self.wheel = None if root.headers or self.sdk_headers or located else session.wheel
        if args.action in ("emit", "loops"):
            self.cc, self.flags, self.config = None, [], None
        else:
            self.cc, self.flags, self.config = self.compiler_settings(session, link_options)

    def compiler_settings(self, session, link_options):
        args = self.args
        cc = shutil.which(args.cc)
        if not cc:
            raise ValueError(f"C compiler {args.cc!r} was not found")
        base = ["-std=c11", "-fPIC", "-O3" if args.profile == "release" else "-O0"]
        flags = []
        if args.thinlto:
            flags.append("-flto=thin")
        if args.target:
            flags.append("--target=" + args.target)
        if self.sdk_headers:
            flags.extend(["-iquote", str(SDK_ROOT)])
        flags.extend(args.cflag)
        native_flags = [*base, "-I", str(RUNTIME), *flags]
        options, flag_key = driver_options(base + flags if self.wheel else native_flags)
        env = compiler_environment()
        native_config = [cc, stamp(cc), flag_key, platform.system(), platform.machine(),
                         env.pop("MACOSX_DEPLOYMENT_TARGET"), env.pop("SDKROOT"),
                         self.wheel or file_stamps(sorted(RUNTIME.glob("*.h")))]
        if any(value is not None for value in env.values()):
            native_config.append(env)
        # The same compiler and flags can target different CPUs on two hosts.
        if any(f.partition("+")[0] in ("-march=native", "-mcpu=native", "-mtune=native")
               for f in options | link_options):
            native_config.append(boot_session() or os.urandom(16).hex())
        if any(f.startswith(("-include", "-imacros")) for f in options):
            includes = ["-iquote", self.quote_dir] if self.quote_dir else []
            key = metadata_key([native_config, includes])
            native_config.append(forced_headers(session, cc, native_flags + includes, key))
        # Each object and receipt needs the same options and runtime file stamps.
        # Encode that identity once instead of repeating it in every SQLite key.
        return cc, native_flags, metadata_key(native_config)

    @property
    def target(self):
        return dict(triple=self.args.target or f"{platform.machine()}-{platform.system().lower()}",
                    flags=self.args.cflag, deployment=os.environ.get("MACOSX_DEPLOYMENT_TARGET"))

    def runtime_inputs(self, sources):
        names = [*sources, "runtime"]
        return names if self.wheel else file_stamps(RUNTIME / (name + ".c") for name in names)

    def compile(self, obj, quote_dir=None):
        """Compile generated C on stdin. Record the headers read by foreign providers."""
        depfile = obj.with_suffix(".d")
        includes = ["-iquote", quote_dir, "-MD", "-MF", depfile, "-MT", "unit"] if quote_dir else []
        with obj.with_suffix(".c").open("rb") as source:
            execute([self.cc, *self.flags, *includes, "-c", *GENERATED_INPUT, "-o", obj], stdin=source)
        if includes:
            # Relative -I and CPATH entries are resolved from the caller's directory.
            return file_stamps(read_dependencies(depfile))

    def runtime_objects(self, session, sources, header):
        if not sources:
            return
        store, work = session.store, session.work
        if self.args.program:
            (work / "program-entry.h").write_bytes(header)

        def compile_runtime(item):
            name, options = item
            source = RUNTIME / (name + ".c")
            runtime_key = encode([self.config, name if self.wheel else stamp(source), options,
                                  header.decode() if name == "program" else None])
            obj = work / (name + ".o")
            cached = store.get("runtime", runtime_key)
            if cached is None:
                execute([self.cc, *self.flags, "-pthread", "-I", work, *options, "-c", source, "-o", obj])
                store.save("runtime", runtime_key, obj.read_bytes())
            else:
                obj.write_bytes(cached)
            return obj, [name, runtime_key]

        with ThreadPoolExecutor() as pool:
            yield from pool.map(compile_runtime, sources.items())

    def link_current(self, store, key):
        if not self.link_inputs:
            return True
        files = store.json("link-files", key)
        return files is not None and self.link_sources.issubset(files) and files_current(files)

    def run_link(self, command, dest):
        if not self.link_inputs:
            execute(command)
            return None
        depfile = dest.with_suffix(".d")
        if self.link_sources:
            command.extend(["-MD", "-MF", depfile, "-MT", "provider"])
        command.extend(self.link_inputs.flags(dest))
        with self.link_inputs.stdout(dest) as trace:
            execute(command, stdout=trace, env={**os.environ, "TMPDIR": dest.parent})
        try:
            # Preserve relative -L and LIBRARY_PATH entries for the next invocation.
            paths = self.link_inputs.files(dest, Path("."))
            if self.link_sources:
                # A driver may compile several sources but report only
                # the last one's dependencies in its single depfile.
                compiled = read_dependencies(depfile) if depfile.is_file() else []
                if not self.link_sources.issubset(map(str, compiled)):
                    raise ValueError("compiler did not report all linked source inputs")
                paths.extend(compiled)
            return file_stamps(paths)
        except ValueError as error:
            # A partial report or mixed diagnostics leave a usable binary.
            print(f"vive package: cannot reuse this link ({error})", file=sys.stderr)
            return None

    def link(self, work, objects, public):
        args = self.args
        products, inputs = {}, None
        dest = work / "library"
        if args.kind == "static":
            execute(["ar", "rcs", dest, *objects, *args.provider_object])
        else:
            linker_flags = [x for x in self.flags if x.startswith(("-flto", "--target="))]
            if self.linux and args.thinlto and shutil.which("ld.lld") and not any("-fuse-ld=" in f for f in args.ldflag):
                linker_flags.append("-fuse-ld=lld")
            if args.kind == "shared":
                symbols = work / "exports"
                if self.darwin:
                    symbols.write_text("".join("_" + name + "\n" for name in public))
                    linker_flags.extend(["-Wl,-dead_strip", "-Xlinker", "-exported_symbols_list", "-Xlinker", str(symbols)])
                elif self.linux:
                    symbols.write_text("{ global: " + " ".join(name + ";" for name in public) + " local: *; };\n")
                    linker_flags.append("-Wl,--version-script=" + str(symbols))
                linker_flags.append("-shared")
            command = [self.cc, *linker_flags, *objects, *args.provider_object, "-pthread", "-lm", *args.ldflag, "-o", dest]
            inputs = self.run_link(command, dest)
            if args.debug_info and self.darwin:
                dsym = work / "symbols.dSYM"
                execute(["dsymutil", dest, "-o", dsym])
                products.update(dsym_files(dsym, dest.name))
        products["executable" if args.program else "library"] = dest
        return products, inputs
