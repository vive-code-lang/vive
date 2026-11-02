"""Issue the retained checked, Rust and C++ programs in their original link orders."""
import gzip
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

from prepare import HERE, inventory, source_cache, stage
from benchmarks.source_patches import patch_environment

REGION = Path("core/bench/hash-storage/region")
SET = Path("core/bench/set-directory")
LAYOUTS = ("clock-first", "kernel-first")
TRIALS = {
    "sparse-bulk": ("clear", "guard-clock", ("e4de8ce7", "0be11667")),
    "occupied-search": ("clear", "search-clock", ("82462b6e", "786695ae")),
    "bitmap-clear": ("clear", "bitmap-clock", ("cd412584", "7bf9fdc5")),
    "word-three": ("word", "word-clock", ("d4896164",)),
    "word-four": ("word", "word-clock", ("82462b6e", "786695ae", "d4896164")),
    "owner-operations": ("owner", "owning-clock", ("cd412584", "7bf9fdc5", "a83376c0")),
    "word-phases": ("phase", "phase-clock", ("cd412584", "7bf9fdc5", "a3c2ab42")),
}


def sources(args, trial):
    _, operator, labels = TRIALS[trial]
    core, ops = inventory("core"), inventory("operators")
    needed = dict.fromkeys((*labels, *(core[n]["issuer"] for n in labels)))
    roles = {k: core[k] for k in needed}
    roles.update({k: ops[k] for k in [operator] + (["phase-build"] if trial == "word-phases" else [])})
    probes = [(args.cache / "source" / k, gzip.decompress((HERE / "recovery" / spec["patch"]).read_bytes()))
              for k, spec in roles.items() if spec.get("patch") and (args.cache / "source" / k).is_dir()]
    args.cache = source_cache(args.cache, "hash-storage", probes)
    return {k: stage(args.repo, args.cache, k, spec) for k, spec in roles.items()}


def run_logged(argv, directory, env, log):
    with log.open("a") as f:
        print(shlex.join(map(str,argv)), file=f, flush=True)
        p = subprocess.run(argv,cwd=directory,env=env,stdout=f,stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(log.read_text()[-4000:])


def issuers(args, locations):
    roles = inventory("core")
    for name, root in locations.items():
        if name not in roles:
            continue
        issuer = roles[name]["issuer"]
        binary = locations[issuer]/"core/.lake/build/bin/nativeC"
        if not binary.is_file():
            lake = shutil.which(args.lake) or args.lake
            env = {**os.environ,"PATH":str(Path(lake).resolve().parent)+os.pathsep+os.environ["PATH"]}
            run_logged([lake,"build","nativeC"],locations[issuer]/"core",env,args.cache/("lake-"+issuer+".log"))
        local = root/"core/.lake/build/bin/nativeC"
        if not local.is_file():
            local.parent.mkdir(parents=True,exist_ok=True)
            local.symlink_to(binary)


def build_env(args, temporary, source, out, fixed_source, fixed_output):
    rust = args.rustc or subprocess.check_output(
        ["rustup","which","--toolchain","1.88.0","rustc"], text=True).strip()
    if not subprocess.check_output([rust,"--version"],text=True).startswith("rustc 1.88.0 "):
        raise ValueError("The original Rust actors use rustc 1.88.0.")
    env = patch_environment(out)
    for key, program, flag in (("CC",args.cc,"-ffile-prefix-map="),("CXX",args.cxx,"-ffile-prefix-map="),
                               ("RUSTC",rust,"--remap-path-prefix=")):
        path = temporary/key.lower()
        options = [str(program),flag+str(source)+"="+fixed_source,flag+str(out)+"="+fixed_output]
        path.write_text("#!/bin/sh\nexec "+shlex.join(options)+' "$@"\n')
        path.chmod(0o755)
        env[key] = str(path)
    return env


def python_env(env, script):
    return {**env,"PYTHONPATH":str(script.parent)+os.pathsep+env.get("PYTHONPATH","")}


def region(args, locations, label):
    root = locations[label]
    dest = args.cache/"products"/("region-"+label)
    if dest.is_dir():
        return dest
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        temporary = Path(tmp)
        out = temporary/"products"
        env = build_env(args,temporary,root,out,"/tmp/xatu-hash-clear-region","/tmp/xatu-hash-region-products")
        script = root/REGION/"measure.py"
        run_logged([sys.executable,"-S",script,"--out",out],root,python_env(env,script),args.cache/("region-"+label+".log"))
        out.rename(dest)
    return dest


def cpp_words(args, reference, operator):
    dest = args.cache/"products/word-cpp"
    if dest.is_dir():
        return dest
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        out = Path(tmp)/"products"
        out.mkdir()
        obj = out/"clock-cpp.o"
        subprocess.run([args.cxx,"-O3","-std=c++20","-march=x86-64-v3","-c",operator/REGION/"clock.cpp",
                        "-o",obj],check=True)
        for kind in ("map_word","set_word"):
            files = [reference/(kind+"-rust-driver.o"),reference/"clock.o",obj]
            for layout, ordered in zip(LAYOUTS,(files,files[::-1]),strict=True):
                subprocess.run([args.cxx,"-Wl,-u,run_"+kind,*ordered,"-pthread","-lm","-ldl",
                                "-o",out/f"{kind}-cpp-{layout}"],check=True)
        out.rename(dest)
    return dest


def phase(args, source, operator, label):
    dest = args.cache/"products"/("phase-"+label)
    if dest.is_dir():
        return dest
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        temp = Path(tmp)
        out = temp/"products"
        env = build_env(args,temp,operator,out,"/tmp/xatu-set-word-operations","/tmp/xatu-set-word-products")
        script = operator/SET/"word-operations/build.py"
        run_logged([sys.executable,"-S",script,"--core",source/"core","--out",out],operator,python_env(env,script),
                   args.cache/("phase-"+label+".log"))
        out.rename(dest)
    return dest


def owner(args, original, source, operator, label):
    dest = args.cache/"products"/("owning-"+label)
    if dest.is_dir():
        return dest
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        temp = Path(tmp)
        core, out = temp/"core",temp/"products"
        shutil.copytree(operator/"core",core)
        for item in ("std","runtime",".lake"):
            (core/item).symlink_to(source/"core"/item)
        env = build_env(args,temp,temp,out,"/tmp/xatu-set-directory","/tmp/xatu-set-operation-products")
        script = core/"bench/owned-collections/set-diagnostics/measure.py"
        roles = inventory("core")
        run_logged([sys.executable,"-S",script,"--out",out,"--previous-set",original/"core/std/owned_hash_set.vive",
                    "--previous-revision",roles["cd412584"]["revision"],"--source-revision",roles[label]["revision"]],
                   core,python_env(env,script),args.cache/("owning-"+label+".log"))
        for kind in ("ordered","mixed"):
            units = out/kind
            for role, lang, body in (("original","previous","previous.o"),("bitmap","vive","set.o"),("rust","rust","rust.a")):
                host = "rust" if lang == "rust" else "vive"
                first = out/f"{kind}-{role}-clock-first"
                shutil.copy2(out/f"{kind}-{lang}",first)
                subprocess.run([env["CC"],"-Wl,-u,"+("run_set" if host=="rust" else "vive_set"),units/body,
                                units/f"set-{host}-clock.o","-pthread","-lm","-ldl",
                                "-o",out/f"{kind}-{role}-kernel-first"],check=True)
        out.rename(dest)
    return dest


def prepare_products(args, trial, located):
    family, operator, roles = TRIALS[trial]
    issuers(args,located)
    (args.cache/"products").mkdir(exist_ok=True)
    if family in ("clear","word"):
        products = {role:region(args,located,role) for role in roles}
        if family == "word":
            products["cpp"] = cpp_words(args,products["d4896164"],located[operator])
        return products
    if family == "phase":
        return {role:phase(args,located[role],located["phase-build"],role) for role in roles}
    return {role:owner(args,located[roles[0]],located[role],located[operator],role) for role in roles[1:]}

