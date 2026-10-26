"""Compare whole-decoder throughput after selecting only the packed full transform."""
import argparse
import datetime
import itertools
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from h264_idct_bench import FRAMES, HERE, OUT, PROFILES, distribution, text


def measure(clients, work, rounds, repeats):
    assert rounds >= 6 and rounds % 6 == 0
    orders = list(itertools.permutations(clients))
    profiles = [profile[0] for profile in PROFILES]
    expected = json.loads((work / "qualified.json").read_text())["streams"]
    observations = []
    rng = random.Random(26423)
    start = datetime.datetime.now(datetime.timezone.utc).isoformat()
    for r in range(rounds):
        cases = profiles[:]
        rng.shuffle(cases)
        for case in cases:
            order = orders[(r + profiles.index(case)) % 6]
            times = {}
            for arm in order:
                ns, frames, digest = map(int, text(clients[arm], "decode", work / (case + ".h264"),
                                                   str(repeats)).split())
                assert frames == FRAMES * repeats and digest == expected[case]["frame_sample"] * repeats
                times[arm] = ns
            observations.append(dict(round=r + 1, case=case, order=order, frames=frames, ns=times))
    end = datetime.datetime.now(datetime.timezone.utc).isoformat()
    summary = {}
    for case in profiles:
        series = [o for o in observations if o["case"] == case]
        summary[case] = {
            "selected_over": {a: distribution([o["ns"]["selected"] / o["ns"][a] for o in series])
                              for a in ("stock", "original")},
            "frames_per_second": {a: distribution([o["frames"] * 1e9 / o["ns"][a] for o in series])
                                  for a in clients},
        }
    return dict(started_utc=start, ended_utc=end, rounds=rounds, repeats=repeats, compiler="d1d2fe3",
                original_source="fba61b1", selected_source="packed full transform; fba61b1 DC",
                summary=summary, rows=observations)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work", type=Path, default=OUT / "bench")
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--original", type=Path, required=True)
    p.add_argument("--selected", type=Path, required=True)
    p.add_argument("--rounds", type=int, default=12)
    p.add_argument("--repeats", type=int, default=24)
    p.add_argument("--json", type=Path, default=HERE / "results/h264-idct/packed-selection-decoder.json")
    args = p.parse_args()
    clients = {k: getattr(args, k).resolve() for k in ("stock", "original", "selected")}
    result = measure(clients, args.work.resolve(), args.rounds, args.repeats)
    args.json.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result["summary"], indent=2))
