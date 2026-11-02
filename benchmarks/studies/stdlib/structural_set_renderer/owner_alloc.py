"""Exchange only the checked result of owner.from's malloc and observe its refusal edge."""
from pathlib import Path
import shutil
import subprocess

from prepare import COLLECTIONS, FLAGS, HERE, POLICIES, provider, run, source


def current_imports(root, entry, target):
    pending = [entry]
    seen = set()
    changed = []
    while pending:
        path = pending.pop().resolve()
        if path in seen:
            continue
        seen.add(path)
        contents = path.read_text()
        imports = [s.removeprefix("import ") for s in contents.splitlines() if s.startswith("import ")]
        pending.extend(path.parent / name for name in imports if name != "storage")
        relative = path.relative_to(root)
        new = target / relative
        new.parent.mkdir(parents=True, exist_ok=True)
        new.write_text(contents.replace("import storage\n", ""))
        if "storage" in imports:
            changed.append(str(relative))
    return sorted(changed)


def alternate_runtime(core, target, repair, historical):
    shutil.copytree(core / "runtime", target, dirs_exist_ok=True)
    header = target / ("vive_core.h" if (target / "vive_core.h").is_file() else "values.h")
    plain = "(uint64_t *)VV_MALLOC(bytes);"
    observed = "(uint64_t *)vv_allocation_result(VV_MALLOC(bytes));"
    original, alternate = (plain, observed) if historical else (observed, plain)
    contents = header.read_text()
    if contents.count(original) != 1:
        raise ValueError(("owner.from allocation site", header))
    if historical:
        shutil.copyfile(repair / "runtime/allocation.h", target / "allocation.h")
        contents = contents.replace("#include <string.h>", '#include <string.h>\n#include "allocation.h"')
    header.write_text(contents.replace(original, alternate))
    return target


def compare(args, gold):
    dest = args.cache / "owner-allocation"
    old = source(args, "stock")
    entry = old / COLLECTIONS / "set.vive"
    changed = current_imports(old, entry, dest / "current-imports")
    actors = {role: provider(args, role) for role in ("candidate", "before", "after")}
    allocations, edges = [], []
    for role, (built, core, _, _) in actors.items():
        target = dest / role
        target.mkdir(parents=True, exist_ok=True)
        alternate = alternate_runtime(core, target / "alternate-runtime", actors["before"][1], role == "candidate")
        units = {"original": built / "set.c"}
        if role != "candidate":
            old_entry = entry if role == "before" else dest / "current-imports" / entry.relative_to(old)
            issued = target / "old-library.c"
            issued.write_text(run([core / ".lake/build/bin/nativeC", "export", old_entry, "set_run", "vive_owned_set"]))
            units = {"original": issued, "shipping": built / "set.c"}
        for library, unit in units.items():
            for runtime, include in (("released", core / "runtime"), ("exchanged", alternate)):
                for policy, flags in POLICIES.items():
                    path = target / library / runtime / policy
                    path.mkdir(parents=True, exist_ok=True)
                    obj = path / "set.o"
                    run([args.cc, *FLAGS, *flags, "-std=c11", "-DVIVE_OBSERVE=0", "-I", include,
                         "-c", unit, "-o", obj])
                    audited = path / "audited"
                    run([args.cc, built / "audit-driver.o", built / "audit.o", obj, "-pthread", "-lm", "-ldl", "-o", audited])
                    probe = path / "owner-edge"
                    run([args.cc, *FLAGS, HERE / "owner_edge.c", obj, "-o", probe])
                    cell = dict(role=role, library=library, runtime=runtime, policy=policy)
                    for reserved in (0, 1):
                        for n in (33, 4096, 65536):
                            p = subprocess.run([audited, str(n), str(reserved), "1"], capture_output=True, text=True, check=True)
                            digest = int(p.stdout.split()[0])
                            if digest != gold[n]:
                                raise ValueError((cell, n, reserved, digest, gold[n]))
                            allocations.append(dict(**cell, n=n, reserved=reserved, digest=digest,
                                                    physical=list(map(int, p.stderr.split()))))
                        for deny in (0, 1, 51):
                            ok, digest, attempts, denied, live = map(int, run([probe, str(reserved), str(deny)]).split())
                            if live or (not denied and (not ok or digest != gold[33])):
                                raise ValueError((cell, reserved, deny, ok, digest, denied, live))
                            edges.append(dict(**cell, n=33, reserved=reserved, deny=deny, accepted=bool(ok), digest=digest,
                                              attempts=attempts, denied=bool(denied), live_payloads=live))
    return dict(repair="afa1e2fb0", changed_imports=changed, allocations=allocations, refusals=edges)
