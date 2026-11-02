"""Compare a case's paired ratios across independent machine and seed cohorts."""
from fnmatch import fnmatchcase


def compare(reports, baseline, minimum_effect=0.0, patterns=()):
    common = set.intersection(*(set(report["results"]) for report in reports))
    rows = []
    for name in sorted(common):
        if patterns and not any(fnmatchcase(name, pattern) for pattern in patterns):
            continue
        observations = [report["results"][name] for report in reports]
        if len({(row["unit"], row["units_per_call"]) for row in observations}) != 1:
            raise ValueError(f"{name}: the cohorts use different units of work")
        if any(baseline not in row["after_over"] for row in observations):
            raise ValueError(f"{name}: the {baseline} baseline is missing from a cohort")
        ratios = [row["after_over"][baseline] for row in observations]
        slower = [r["interval95"] is not None and r["interval95"][0] > 1
                  and r["median"] >= 1 + minimum_effect for r in ratios]
        faster = [r["interval95"] is not None and r["interval95"][1] < 1
                  and r["median"] <= 1 / (1 + minimum_effect) for r in ratios]
        if all(slower):
            status = "slower"
        elif all(faster):
            status = "faster"
        elif any(slower) and any(faster):
            status = "mixed"
        else:
            status = "unresolved"
        rows.append({"case": name, "unit": observations[0]["unit"], "status": status, "ratios": ratios})
    return rows


def render_comparison(reports, rows, status, limit):
    for index, report in enumerate(reports, 1):
        print(f'# cohort {index}: {report["host"]["cpu"]}, seed {report["seed"]}, {report["blocks"]} blocks')
    if status:
        rows = [row for row in rows if row["status"] == status]
    if status == "faster":
        rows.sort(key=lambda row: max(r["median"] for r in row["ratios"]))
    else:
        rows.sort(key=lambda row: min(r["median"] for r in row["ratios"]), reverse=True)
    print("case\tunit\tstatus\t" + "\t".join(f"cohort {i + 1} ratio [95%]" for i in range(len(reports))))
    for row in rows[:limit]:
        def show(ratio):
            interval = ratio["interval95"]
            bounds = f" [{interval[0]:.3f}, {interval[1]:.3f}]" if interval else ""
            return f'{ratio["median"]:.3f}{bounds}'
        print("\t".join([row["case"], row["unit"], row["status"], *map(show, row["ratios"])]))
