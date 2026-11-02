"""Replay the original native owner, tag and guarded backing observations."""
import base64
import subprocess


def status_lines(wire, encoding):
    results = []
    action = b"encode " if encoding else b"decode "
    for iteration in range(2):
        marker = action + str(iteration).encode() + b" "
        fields = wire.split(marker, 1)[1].split(b"\n", 1)[0].split()
        results.append(list(map(int, fields)))
    return results


def inspect(actors, guard, historical, origin, arm, full, cpu):
    prefix = ["taskset", "-c", str(cpu)] if cpu is not None else []
    old_arm = "stock" if arm == "stock" else "external"
    records = historical["actor_results"][origin + "/" + old_arm]
    expected = historical["actor_wires"]
    cases = sorted(expected)
    if not full:
        cases = [k for k in cases if k.split("-")[2:] in
                 [list(map(str, shape)) for shape in ((0, 0, 1, 0), (1, 0, 1, 1), (0, 6, 1, 0),
                                                      (0, 7, 0, 0), (0, 8, 1, 0), (0, 10, 1, 0))]]
    wires, legacy = 0, 0
    for case in cases:
        params = list(map(int, case.split("-")))
        observed = subprocess.run([*prefix, actors, *map(str, params)], capture_output=True)
        calls = status_lines(observed.stdout, params[0])
        if observed.returncode or b"closed 1 " not in observed.stdout[-24:] or calls != records["outcomes"][case]:
            raise RuntimeError((origin, arm, case, calls, observed.returncode, observed.stderr[-300:]))
        if observed.stdout == base64.b64decode(expected[case]):
            wires += 1
        elif old_arm == "stock" and params[3] == 7:
            # Layout 7 shortens only the declared red-plane view. The stock codec
            # uses the same initialized 32 KiB backing, addresses and strides as
            # layout 0. Its complete output must equal that retained full-view wire.
            full_view = params.copy()
            full_view[3] = 0
            gold = base64.b64decode(expected["-".join(map(str, full_view))])
            if observed.stdout != gold: raise RuntimeError((origin, arm, case, "full backing control"))
            wires += 1
            legacy += 1
        else:
            raise RuntimeError(f"{origin}/{arm} changed complete callback output for {case}")
    guards = historical["guards"][origin + "/" + old_arm]
    refused = faults = 0
    for label, gold in guards.items():
        proc = subprocess.run([*prefix, guard, *label.split("-")], capture_output=True)
        actual = {"rc": proc.returncode, "wire": proc.stdout.decode().splitlines()}
        if actual != gold: raise RuntimeError((origin, arm, label, actual, gold))
        faults += int(proc.returncode < 0)
        refused += int(b"send -1094995529" in proc.stdout)
    return {"origin": origin, "arm": arm, "actor_cases": len(cases), "complete_actor_wires": wires,
            "legacy_short_owner_full_backing_control": legacy, "guard_cases": len(guards),
            "protected_faults": faults, "invalid_data_refusals": refused}
