"""Run the original 17/18/19 promoted-key histories against each checked treatment."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import shutil
import tempfile

from benchmarks.studies.stdlib.btree_split_routing.prepare import SOURCES, ISSUERS, command, issuer, restart_source, stage


def verify_split(args, roles):
    histories = {key: [(0,2*k,k) for k in range(14)] + [(0,key,231),(2,key,0)] for key in (17,18,19)}
    checked = []
    for role in roles:
        if role not in ISSUERS:
            continue
        source = restart_source(args) if role == "restart" else stage(args, SOURCES[role])
        core = issuer(args,ISSUERS[role])
        ordered = source / "bench/ordered"
        spec = spec_from_file_location("routing_shape", ordered / "check.py")
        module = module_from_spec(spec)
        spec.loader.exec_module(module)
        with tempfile.TemporaryDirectory() as temporary:
            work = Path(temporary)
            for name in ("key_value.vive","word_ranges.vive"):
                shutil.copyfile(source / "std" / name, work / name)
            program = work / "shape.vive"
            program.write_text((source / "std/btree.vive").read_text() + "\n" + (ordered / "shape.inc").read_text())
            unit = work / "shape.c"
            with unit.open("w") as out:
                command(core / ".lake/build/bin/nativeC", "export", program, "shape_trace", "vive_shape", stdout=out)
            for entry in (0,1):
                exe = work / ("shape-" + str(entry))
                command(args.cc,"-O2","-std=c11","-I",core/"runtime","-DSHAPE_ENTRY="+str(entry),
                        ordered / "shape_driver.c", source / "bench/byte_trace_driver.c", unit,"-o",exe)
                for key, history in histories.items():
                    # The original observer checks all operation results, entries,
                    # key bounds, node occupancy, depth, slots and free lists.
                    depth = module.verify(exe,history)
                    checked.append(dict(role=role,entry_ticket=bool(entry),key=key,
                                        operations=len(history),levels=depth+1))
    return checked
