"""Run the original producer and retain its actual named Callgrind commands."""
import csv
import json
from pathlib import Path
import runpy
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import PROFILES

profile, source, issuer, products = sys.argv[1:]
source, issuer, products = map(Path, (source, issuer, products))
family, _, _, script, table, _ = PROFILES[profile]
pins = json.loads((source.parent / "source.json").read_text())
roots = {str(source): pins["source"], str(issuer): pins["issuer"]}
commands = []
execute = subprocess.run


def observe(argv, *args, **kwargs):
    values = list(map(str, argv))
    # Git archives carry the revisions resolved during staging. The historical
    # producer asks its original worktrees for those revisions at the end.
    if values[:2] == ["git", "-C"] and values[3:] == ["rev-parse", "HEAD"]:
        return subprocess.CompletedProcess(argv, 0, stdout=roots[values[2]] + "\n", stderr="")
    result = execute(argv, *args, **kwargs)
    if values[0] == "valgrind":
        index = next(i for i, arg in enumerate(values) if arg.startswith("--callgrind-out-file="))
        commands.append({"flags": values[1:index], "program": str(Path(values[index + 1]).relative_to(products)),
                         "args": values[index + 2:], "digest": int(result.stdout)})
    return result


operator = source / "bench" / family / script
sys.path.insert(0, str(operator.parent))
sys.argv = [str(operator), *([str(source)] if script == "range_cost.py" else []), str(issuer), str(products)]
subprocess.run = observe
try:
    runpy.run_path(str(operator), run_name="__main__")
finally:
    subprocess.run = execute
profiles = json.loads((products / "profiles.json").read_text())
with (products / "paired.tsv").open() as stream:
    cells = list(csv.DictReader(stream, delimiter="\t"))
with (operator.parent / "results" / table).open() as stream:
    originals = {(r["kind"], r["n"], r["operation"]): r for r in csv.DictReader(stream, delimiter="\t")}
observations = []
pairs = zip(commands, profiles, strict=True)
for cell in cells:
    key = cell["kind"], cell["n"], cell["operation"]
    for column in list(cell)[3:]:
        command, sample = next(pairs)
        if column != sample["role"] + "_" + sample["scope"] or sample["Ir"] != int(cell[column]):
            raise ValueError(f"historical profile and table disagree on {key} {column}")
        observations.append(dict(kind=key[0], n=int(key[1]), operation=key[2], role=sample["role"],
                                 scope=sample["scope"], Ir=sample["Ir"], original_Ir=int(originals[key][column]),
                                 edges=sample["edges"], **command))
if len(observations) != len(commands):
    raise ValueError("the original producer left a Callgrind command unaccounted for")
(products / "actors.json").write_text(json.dumps(observations, indent=2) + "\n")
