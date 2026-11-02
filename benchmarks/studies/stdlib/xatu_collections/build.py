"""Build one elapsed executable and separate observers for each registered subject."""
from dataclasses import dataclass
from pathlib import Path
import json
import platform
import shutil

from benchmarks.studies.runtime.common import Native
from .sources import HERE, ROOT, SOURCES, restore

SHAPES = ("consecutive", "mixed-word", "low-eight-zero")
X86 = platform.machine().lower() in {"amd64", "x86_64"}
ARCH = ["-march=x86-64-v3"] if X86 else []


@dataclass
class Product:
    role: str
    entry: str
    defines: list
    objects: list
    shapes: tuple = ()


class Build:
    def __init__(self, args, out):
        self.args, self.out = args, out
        self.shared = out / "shared"
        self.shared.mkdir(parents=True, exist_ok=True)
        self.natives, self.sources, self.rust = {}, {}, {}
        self.observer = None
        for label, core in (("before", args.before_core), ("after", args.after_core)):
            if core is None: continue
            folder = out / label
            folder.mkdir(exist_ok=True)
            self.natives[label] = Native(core, folder, args)
        self.host = self.natives["after"]

    def cc(self, file, name, *, cpp=False, flags=()):
        return self.host.object(file, name, cpp=cpp, flags=[*ARCH, *flags])

    def tree(self, label, variant):
        key = (label, variant)
        if key not in self.sources:
            folder = self.out / "source" / label / variant
            self.sources[key] = restore(folder, variant, storage_directive=self.natives[label].storage_directive)
        return self.sources[key]

    def checked(self, label, role, file, procedure, defs, *, grant=False, shapes=()):
        n = self.natives[label]
        key = role.replace("-", "_")
        src = n.export(key, file, procedure, [file] if grant else [])
        obj = n.object(src, key, flags=ARCH)
        return Product(label + "-" + role, "vive_" + key, defs, [obj], shapes)

    def rustlib(self, name, file):
        if name not in self.rust:
            target = self.shared / (name + ".a")
            flags = ["-Ctarget-cpu=x86-64-v3"] if X86 else []
            self.host.run([self.args.rustc, "--edition=2021", "--crate-type=staticlib",
                           "-Copt-level=3", "-Cpanic=abort", *flags, file, "-o", target])
            self.rust[name] = target
        return self.rust[name]

    def hash_rust(self):
        file = self.shared / "hash_controls.rs"
        shutil.copyfile(HERE / file.name, file)
        shutil.copyfile(self.tree("after", "removal") / "packed-lookup/controls.rs", self.shared / "packed_controls.rs")
        return self.rustlib("hash", file)

    def defaults(self, kind):
        proc = kind + "_series"
        result = []
        for label in self.natives:
            for variant in (("eager", "four", "eight") if kind == "map" else ("eager", "eight")):
                file = self.tree(label, variant) / "hash-storage" / ("empty_" + kind + ".vive")
                result.append(self.checked(label, kind + "-" + variant, file, proc, ["SERIES"]))
        cpp = self.cc(SOURCES / "defaults" / ("empty_" + kind + ".cpp"), "cpp_" + proc, cpp=True)
        result.extend([Product("cpp", "vive_" + proc, ["SERIES"], [cpp]),
                       Product("rust", "rust_" + proc, ["SERIES"], [self.hash_rust()])])
        return result

    def phases(self):
        result = []
        for label in self.natives:
            for shape, name in enumerate(SHAPES):
                file = self.tree(label, "eight") / "hash-storage/region" / (name + ".vive")
                result.append(self.checked(label, "phases-" + name, file, "map_phases", ["PHASES"],
                                           grant=True, shapes=(shape,)))
        defs = ["PHASES", "SHAPED"]
        result.extend([Product("cpp", "cpp_phases", defs, [self.cc(HERE / "hash_controls.cpp", "cpp_phases", cpp=True)]),
                       Product("rust", "rust_phases", defs, [self.hash_rust()])])
        return result

    def removal(self):
        result = []
        for label in self.natives:
            file = self.tree(label, "removal") / "packed-lookup/removal_series.vive"
            for name, proc in (("window", "remove_window_series"), ("copied", "remove_owned_series")):
                result.append(self.checked(label, "remove-" + name, file, proc, ["REMOVAL"], grant=True))
        cpp = self.cc(SOURCES / "removal/removal_series.cpp", "cpp_removal", cpp=True)
        result.extend([Product("cpp", "vive_removal_series", ["REMOVAL"], [cpp]),
                       Product("rust", "rust_removal", ["REMOVAL"], [self.hash_rust()])])
        for p in result:
            fixture = self.cc(self.tree("after", "removal") / "packed-lookup/fixture.c", "wire_" + p.role,
                              flags=["-DENTRY=" + p.entry])
            p.objects.insert(0, fixture)
        return result

    def packed(self):
        result = []
        for label in self.natives:
            bench = self.tree(label, "packed")
            measure = bench / "btree-page-split/measure.vive"
            result.extend([
                self.checked(label, "packed", measure, "page_split_word_map", ["PACKED"], grant=True),
                self.checked(label, "online", measure, "online_split_word_map", ["PACKED", "ONLINE"], grant=True),
                self.checked(label, "flat", bench / "btree-order/split_cost.vive", "split_word_map",
                             ["PACKED", "FLAT"], grant=True),
            ])
        source = self.tree("after", "packed") / "btree-order"
        result.extend([Product("cpp", "vive_measure_map", ["PACKED", "FLAT"],
                               [self.cc(source / "split_cost.cpp", "cpp_split", cpp=True)]),
                       Product("rust", "vive_measure_map", ["PACKED", "FLAT"],
                               [self.rustlib("split", source / "split_cost.rs")])])
        return result

    def record(self):
        meta = json.loads((SOURCES / "record/frames.json").read_text())
        frames = [bytes.fromhex(row) for row in meta["records"].values()]
        sorted_frames = [b"".join(sorted((row[i:i+8] for i in range(0, 48, 8)),
                                         key=lambda r: int.from_bytes(r[4:], "little"))) for row in frames]
        def array(name, values):
            rows = ["{" + ",".join(map(str, v)) + "}" for v in values]
            return f"static const unsigned char {name}[][48]={{" + ",".join(rows) + "};\n"
        (self.shared / "frames.h").write_text(array("images", frames) + array("sorted_images", sorted_frames))
        if self.args.comparator_object:
            cmp = self.shared / "ffmpeg-brstm.o"
            self.host.run([self.args.objcopy, "--globalize-symbol=sort_offsets", self.args.comparator_object, cmp])
        elif X86 and platform.system() == "Linux":
            body = bytes.fromhex(meta["x86_64_text_hex"])
            asm = self.shared / "ffmpeg-sort-offsets.S"
            asm.write_text(".text\n.globl sort_offsets\n.type sort_offsets,@function\nsort_offsets:\n.byte "
                           + ",".join(hex(b) for b in body)
                           + '\n.size sort_offsets,.-sort_offsets\n.section .note.GNU-stack,"",@progbits\n')
            cmp = self.shared / "sort-offsets.o"
            self.host.run([self.args.cc, "-c", asm, "-o", cmp])
        else:
            cmp = self.cc(SOURCES / "record/ffmpeg_sort_offsets.c", "ffmpeg_sort_offsets")
        support = self.cc(HERE / "record_controls.cpp", "record_cpp", cpp=True)
        result = []
        for label in self.natives:
            for variant in ("record-initial", "record-run-aware"):
                source = self.tree(label, variant) / "mutable-records/borrowed.vive"
                p = self.checked(label, variant, source, "borrowed_sort", ["RECORD"], grant=True)
                p.objects.extend([support, cmp])
                result.append(p)
        for name in ("cpp", "libc", "rust"):
            wrapper = support if name == "cpp" else self.cc(HERE / "record_controls.cpp", name + "_record",
                                cpp=True, flags=["-D" + name.upper() + "_RECORD"])
            objects = [wrapper, cmp]
            if name == "rust":
                objects.append(self.rustlib("record", ROOT / "core/bench/mutable-records/cost.rs"))
            result.append(Product(name, "controlled_record", ["RECORD"], objects))
        return result

    def executable(self, family, product, observer):
        name = family + "-" + product.role + "-" + observer
        folder = self.shared / name
        flags = ["-D" + d for d in product.defines] + ["-DENTRY=" + product.entry, "-I", self.shared]
        objects = list(product.objects)
        if observer == "allocation":
            flags += ["-DOBSERVE"]
            if self.observer is None:
                self.observer = self.cc(HERE / "observe.c", "allocator", flags=[
                    "-D_GNU_SOURCE", "-I", ROOT / "core/bench/owned-vector"])
            objects.append(self.observer)
        elif observer == "instructions":
            flags += ["-DGUEST"]
        driver = self.cc(HERE / "driver.c", name, flags=flags)
        libs = ["-ldl", "-lm"] if platform.system() == "Linux" else []
        self.host.run([self.args.cxx, "-pthread", driver, *objects, *libs, *self.args.link_args, "-o", folder])
        return folder
