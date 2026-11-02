from pathlib import Path
import json
import os
import shutil
import sys
import subprocess
import tempfile
from history import HERE, read

ROOT=HERE.parents[3]
CFLAGS=["-O3","-march=x86-64-v3"]
RFLAGS=["--edition=2021","--crate-type=staticlib","-Copt-level=3","-Ctarget-cpu=x86-64-v3","-Cpanic=abort"]


def sdk(args,family,role):
    name=role if role in ("before","after") else family
    given=getattr(args,name+"_core")
    if given:return given.resolve()
    folder=args.cache/"issuers"/name;root=folder/"core"
    if (root/".lake/build/bin/nativeC").exists():return root
    patches=read("issuer-patches.json.gz")
    spec=patches.get(name,{"base":{"before":"b5df8260c36f9208b1617c1a51c9fc84aace0bed","after":"c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}.get(name)})
    folder.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryFile()as f:
        subprocess.run(["git","-C",args.repo,"archive",spec["base"],"core"],stdout=f,check=True);f.seek(0)
        subprocess.run(["tar","-xf","-","-C",folder],stdin=f,check=True)
    if spec.get("patch"):subprocess.run(["git","apply","--whitespace=nowarn","-"],input=spec["patch"].encode(),cwd=folder,env=dict(os.environ,GIT_CEILING_DIRECTORIES=str(folder.parent.resolve())),check=True)
    subprocess.run([args.lake,"build","nativeC","vive"],cwd=root,check=True)
    return root


def stage(args,family,role):
    graph=read("source-graphs.json.gz");spec=graph["roles"][family+"/"+role]
    root=args.cache/"graphs"/family/role
    for name, blob in (spec["files"] | graph["fixtures"][family]["files"]).items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        source = graph["git_blobs"][blob]
        if family == "stable" and role == "after" and path.suffix == ".vive":
            source = "".join(line for line in source.splitlines(keepends=True)
                             if line.strip() != "import storage")
        path.write_text(source)
    return root/"core",root/"core/bench"/("mutable-records" if family=="record"else "stable-sort-by")


def comparator(args, out):
    if args.comparator_object:
        # sort_offsets is a self-contained leaf in the registered x86-64 SDK.
        # A normal brstm.o also holds the demuxer and its FFmpeg dependencies.
        obj = args.comparator_object
        listing = subprocess.check_output(
            ["objdump", "--section-headers", "--syms", obj], text=True
        ).splitlines()
        rows = [line.split() for line in listing]
        symbol = next(row for row in rows if row[-1:] == ["sort_offsets"] and "F" in row)
        section = next(row for row in rows if len(row) >= 7 and
                       row[0].isdigit() and row[1] == symbol[-3])
        offset = int(section[5], 16) + int(symbol[0], 16) - int(section[3], 16)
        size = int(symbol[-2], 16)
        text = obj.read_bytes()[offset:offset + size]
    else:
        fixture = HERE.parent / "xatu_collections/sources/record/frames.json"
        text = bytes.fromhex(json.loads(fixture.read_text())["x86_64_text_hex"])

    asm = out / "offsets.S"
    asm.write_text(
        ".text\n.globl sort_offsets\n.type sort_offsets,@function\nsort_offsets:\n"
        + ".byte " + ",".join(str(byte) for byte in text) + "\n"
        + '.size sort_offsets,.-sort_offsets\n.section .note.GNU-stack,"",@progbits\n'
    )
    obj = out / "offsets.o"
    subprocess.run([args.cc, "-c", asm, "-o", obj], check=True)
    return obj


def record(args,role,original):
    out=args.cache/"products/record"/role
    paths={l:out/l for l in original["config"]["layouts"]}
    capture=out/"capture"
    if capture.is_file():return paths,capture
    out.mkdir(parents=True,exist_ok=True)
    library,fixture=stage(args,"record",role if role in ("candidate","previous","before","after")else "candidate")
    images=original["source"]["candidate"]["records"]
    frame=[bytes.fromhex(images[label])for label in original["config"]["labels"]]
    (out/"record_images.h").write_text('static const unsigned record_counts[] = {'+','.join(str(len(x)//8)for x in frame)+'};\nstatic const unsigned char record_images[][2048] = {'+','.join('{'+','.join(str(v)for v in x)+'}'for x in frame)+'};\n')
    cmp=comparator(args,out);extra=[];defines=[]
    if role in ("candidate","previous","before","after"):
        core=sdk(args,"record",role);source=fixture/"borrowed.vive";unit=out/"unit.c"
        with unit.open("wb")as f:subprocess.run([core/".lake/build/bin/nativeC","export",source,"borrowed_sort","vive_record_sort","--trust-foreign-module",source],stdout=f,check=True)
        body=out/"vive.o";subprocess.run([args.cc,*CFLAGS,"-std=c11","-I",core/"runtime","-c",unit,"-o",body],check=True);extra=[body];defines=["-DVIVE_SORT"]
    elif role=="rust":
        lib=out/"rust.a";subprocess.run([args.rustc,*RFLAGS,fixture/"cost.rs","-o",lib],check=True);extra=[lib];defines=["-DRUST_SORT"]
    elif role=="cpp":
        obj=out/"cpp.o";subprocess.run([args.cxx,*CFLAGS,"-std=c++17","-c",HERE/"record_cpp.cpp","-o",obj],check=True);extra=[obj];defines=["-DRUST_SORT","-Drust_record_sort=cpp_record_sort"]
    driver=out/"body.o"
    subprocess.run([args.cc,*CFLAGS,"-std=c11",*defines,"-I",out,"-c",fixture/"cost.c","-o",driver],check=True)
    asm=out/"padding.S";asm.write_text('.text\n.balign 64\n.fill 521,1,0x90\n.section .note.GNU-stack,"",@progbits\n')
    pad=out/"padding.o";subprocess.run([args.cc,"-c",asm,"-o",pad],check=True)
    cc=args.cxx if role=="cpp"else args.cc
    for l,exe in paths.items():
        subprocess.run([cc,*CFLAGS,*([pad]if l=="clock-padded"else []),driver,*extra,cmp,"-lm","-ldl","-pthread","-o",exe],check=True)
    text=(fixture/"cost.c").read_text().replace('assert(argc==3);','''#ifdef VIVE_SORT
    if (argc==2 && strcmp(argv[1],"refuse")==0) {
        _Alignas(uint32_t) uint8_t input[48]; memcpy(input,record_images[0],48);
        uint64_t comparisons=99;
        bool ok=vive_record_sort(input,48,49,1,8,&comparisons);
        if (ok || memcmp(input,record_images[0],48)) return 2;
        ok=vive_record_sort(input,48,0,0,8,&comparisons);
        return !ok || comparisons || memcmp(input,record_images[0],48);
    }
#endif
    assert(argc==3);''').replace('_Alignas(uint32_t) uint8_t data[256*8];','_Alignas(uint32_t) uint8_t guard[256*8+16]; memset(guard,0xa5,sizeof(guard)); uint8_t *data=guard+8;').replace('elapsed+=ns()-start;','''elapsed+=ns()-start;
        for(unsigned j=0;j<8;++j) if(guard[j]!=0xa5 || data[size+j]!=0xa5) return 2;
        fwrite(data,1,size,stdout);''').replace('printf("%"PRIu64','fprintf(stderr,"%"PRIu64')
    src=out/"capture.c";src.write_text(text);cap=out/"capture.o"
    subprocess.run([args.cc,*CFLAGS,"-std=c11",*defines,"-I",out,"-c",src,"-o",cap],check=True)
    subprocess.run([cc,*CFLAGS,cap,*extra,cmp,"-lm","-ldl","-pthread","-o",capture],check=True)
    return paths,capture


def stable_group(args,role):
    out=args.cache/"products/stable"/role
    if (out/"clock-config.json").exists():return out
    out.parent.mkdir(parents=True,exist_ok=True)
    library,fixture=stage(args,"stable",role);core=sdk(args,"stable",role)
    # Export performs checked admission on SDKs that ship only the nativeC entry.
    text=(fixture/"perf.py").read_text()
    if role == "after":
        text = text.replace("'import storage\\nimport '", "'import '")
    if not (core/".lake/build/bin/vive").is_file():text=text.replace("    run([bins/'vive','check',source])\n","")
    # The producer recorded revisions with git -C on its three original checkouts.
    spec=read("source-graphs.json.gz")["roles"]["stable/"+role]
    pins={"candidate":"119057fbf7598f2c3c79caef98528a2cd94cc004","before":"b5df8260c36f9208b1617c1a51c9fc84aace0bed","after":"c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
    for name,value in (("library",spec["library"]),("here",spec["fixture"]),("issuer",pins[role])):
        text=text.replace("run(['git','-C',"+name+",'rev-parse','HEAD']).strip()",repr(value))
    prep=fixture/"prepare.py";prep.write_text(text)
    temp=Path(tempfile.mkdtemp(dir=out.parent));temp.rmdir()
    try:
        subprocess.run([sys.executable,prep,core,temp,library],env=dict(os.environ,CC=str(args.cc),CXX=str(args.cxx),RUSTC=str(args.rustc)),stdout=subprocess.DEVNULL,check=True)
        temp.rename(out)
    finally:
        if temp.exists():shutil.rmtree(temp)
    return out


def stable(args,role,original):
    parent=role if role in ("candidate","before","after")else "candidate"
    out=stable_group(args,parent);subject=role if role in ("cpp","rust") else "vive"
    paths={l:out/subject/l for l in original["config"]["layouts"]}
    cap=out/subject/"capture"
    if cap.exists():return paths,cap
    _,fixture=stage(args,"stable",parent)
    driver=out/subject/"capture-driver.o";cc=args.cxx if role=="cpp"else args.cc
    if subject=="vive":
        flags=["-DVIVE_SORT"];objects=[out/"word.o",out/"held.o"]
    elif subject=="cpp":
        flags=[];src=out/"capture.cpp"
        text=(fixture/"cost.cpp").read_text().replace("    sort_clock_end(shape);","    sort_clock_end(shape);\n    for (auto const& item : v) successor_word(key(item));")
        src.write_text('#include <cstdint>\nextern "C" void successor_word(std::uint64_t);\n'+text)
        obj=out/"capture-cpp.o";subprocess.run([cc,*CFLAGS,"-std=c++17","-c",src,"-o",obj],check=True);objects=[obj]
    else:
        flags=[];src=out/"capture.rs"
        text=(fixture/"cost.rs").read_text().replace("    unsafe { sort_clock_end(shape); }","    unsafe { sort_clock_end(shape); }\n    for item in data.iter() { unsafe { successor_word(encoded(item)); } }")
        src.write_text('extern "C" { fn successor_word(value:u64); }\n'+text)
        obj=out/"capture-rust.a";subprocess.run([args.rustc,*RFLAGS,src,"-o",obj],check=True);objects=[obj]
    subprocess.run([args.cc,*CFLAGS,"-std=c11",*flags,"-c",HERE/"stable_capture.c","-o",driver],check=True)
    subprocess.run([cc,*CFLAGS,driver,*objects,"-lm","-ldl","-pthread","-o",cap],check=True)
    return paths,cap


def stable_functional(args, role, kind):
    """Build the original fallible caller and its owner-ledger observer."""
    core = sdk(args, "stable", role)
    _, fixture = stage(args, "stable", role)
    directory = args.cache / "products/stable" / role / "functional" / kind
    executable = directory / "client"
    if executable.is_file():
        return executable
    directory.mkdir(parents=True, exist_ok=True)
    filename, procedure = ("words.vive", "sort_case") if kind == "word" else ("held.vive", "held_sort_case")
    entry = directory / "entry.vive"
    storage = "import storage\n" if role != "after" else ""
    entry.write_text(storage + "import " + os.path.relpath(fixture / filename, directory) + "\n")
    with (directory / "unit.c").open("wb") as output:
        subprocess.run([core / ".lake/build/bin/nativeC", "export", entry,
                        procedure, "vive_sort_case"], stdout=output, check=True)
    flags = ["-DHELD"] if kind == "held" else []
    subprocess.run([args.cc, *CFLAGS, "-std=c11", *flags, "-I", directory,
                    "-I", core / "runtime", fixture / "native.c", "-o", executable], check=True)
    return executable


def record_counter(args, role):
    directory = args.cache / "products/record" / role
    program = directory / "comparison-client"
    if not program.exists():
        wrapper = directory / "compare-calls.o"
        subprocess.run([args.cc, *CFLAGS, "-std=c11", "-c", HERE / "compare_calls.c",
                        "-o", wrapper], check=True)
        components = {"cpp": ["cpp.o"], "rust": ["rust.a"], "libc": []}
        objects = [directory / name for name in components.get(role, ["vive.o"])]
        linker = args.cxx if role == "cpp" else args.cc
        subprocess.run([linker, *CFLAGS, directory / "capture.o", *objects, wrapper,
                        directory / "offsets.o", "-Wl,--wrap=sort_offsets", "-lm", "-ldl",
                        "-pthread", "-o", program], check=True)
    return program
