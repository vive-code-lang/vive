"""Read the original registered filter clocks and construct their bounded jobs."""
import json
from pathlib import Path
from statistics import median
import sys

from model import Job

HERE = Path(__file__).resolve().parent
ORIGINS = ("git", "official")


def requested(products, name):
    return not products.requested_jobs or name in products.requested_jobs


def readings(path):
    return [tuple(map(int, line.split())) for line in path.read_text().splitlines()]


def totals(path):
    return [row[-1] for row in readings(path)]


def graph_clock(path):
    rows = readings(path)
    values = [elapsed for elapsed, _ in rows[1:]]
    return {"operation_ns": median(values), "registered_group_ns": values, "observed_totals": [r[-1] for r in rows]}


def slice_clock(path):
    rows = readings(path)
    graph = [r[0] for r in rows[1:]]
    slices = [r[1] for r in rows[1:]]
    return {"operation_ns": median(slices), "registered_slice_group_ns": slices,
            "registered_graph_group_ns": graph, "pixel_sums": [r[-1] for r in rows]}


def pcm_fixture(study, products):
    return products.inputs.get("luckynight", study.output(products.cache) / "inputs/luckynight.f32le")


def audio_job(study, products, origin, name, shape, roles, proof=False):
    n, fmt, channels, mode = shape
    loops = 512 if n == 64 else 64
    clip = pcm_fixture(study, products)
    argv = [n, fmt, channels, mode, loops, clip]
    commands = {label: [study.exe(products, origin+"-"+role), *argv] for label, role in roles.items()}
    qualification = None
    observation = totals
    if proof:
        qualification = {label: [study.exe(products, origin+"-"+role+"-proof"),
                                 n, fmt, channels, mode, 1, clip] for label, role in roles.items()}
        observation = Path.read_bytes
    return Job(name, commands, observation, 5 * loops, "registered frame pulls",
               inner_timer=graph_clock, qualification=qualification, operation_units=loops)


def counter(path):
    data = json.loads(path.read_text())
    return {"guest_instructions": data["guest_instructions"],
            "guest_instructions_per_scalar": data["guest_instructions_per_scalar"],
            "observed_totals": data["observed_totals"]}


def instruction_job(study, products, origin, name, shape, roles, selected):
    n, fmt, channels, mode = shape
    clip = pcm_fixture(study, products)
    commands = {label: [sys.executable, HERE / "instructions.py", selected, study.exe(products, origin+"-"+role),
                        n, fmt, channels, mode, clip] for label, role in roles.items()}
    proof = selected == "silencedetect"
    suffix = "-proof" if proof else ""
    qualification = {label: [study.exe(products, origin+"-"+role+suffix), n, fmt, channels, mode, 1, clip]
                     for label, role in roles.items()}
    return Job(name, commands, Path.read_bytes if proof else totals, n * channels * 10,
               "scalars in ten registered pulls", inner_timer=counter, qualification=qualification)
