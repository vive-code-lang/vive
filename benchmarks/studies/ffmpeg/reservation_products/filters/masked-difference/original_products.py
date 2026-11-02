"""Run supplied original Linux, fatal Clang and G4 products with their recorded complete frame outputs."""
import json
import os
from pathlib import Path
import subprocess


def replay(raw, kind, first, origins, arms, cases, full, command):
    captured = kind == "threshold" and not first
    default_arms = ("saturated", "inverse") if captured else ("original", "native", "checked")
    roles = arms or default_arms
    environment = os.environ | {"LD_LIBRARY_PATH": str(raw/("guest/lib" if captured else "native-libraries"))}
    guest = ([raw/"guest/qemu-ppc", "-cpu", "g4", "-L", raw/"guest/g4"] if captured
             else [raw/"g4/qemu-ppc", "-cpu", "g4", "-L", raw/"g4"])
    reports = {}
    for origin in origins:
        for role in roles:
            targets = ("x86", "fatal", "g4") if full and role != "inverse" else ("x86",)
            for target in targets:
                label = "single-operation" if role == "inverse" else role.removeprefix("clamp-")
                if label == "stock":
                    label = "original"
                root = raw/"programs"/origin
                product = root/label/target if captured else root/target/label
                expected = json.loads((product/"rows.json").read_text())
                keys = cases or (list(expected) if full else list(expected)[:2])
                for key in keys:
                    argv, extra = command(kind, key)
                    prefix = guest if target == "g4" else []
                    result = subprocess.run([*prefix, product/"held", *argv],
                                            env=environment | extra,
                                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=65)
                    observation = {"status": result.returncode, "wire": result.stdout.decode()}
                    if observation != expected[key]:
                        raise ValueError((origin, role, target, key, observation, expected[key]))
                reports["/".join((origin, role, target))] = {"calls": len(keys)}
    return {"filter": kind, "products": "original captured" if captured else "original first registration",
            "complete_wires": sum(x["calls"] for x in reports.values()), "profiles": reports}
