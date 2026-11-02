"""Count guest events inside one complete exported cursor call."""
import os

from benchmarks.studies.stdlib.marked import event_totals
from benchmarks.studies.core.cursor_views.products import command


def profile(cases, actors, model, out):
    out.mkdir(parents=True, exist_ok=True)
    rows = []
    for kind, count, mode, layout in cases:
        for arm, product in actors.items():
            executable = product / f'{kind}-{layout}'
            symbol = ('run_' if arm in ('rust', 'cpp') else 'vive_') + kind
            raw = out / f'{kind}-{count}-{mode}-{layout}-{arm}.callgrind'
            text = command(['valgrind', '--tool=callgrind', '--quiet', '--collect-atstart=no',
                            '--toggle-collect=' + symbol, '--branch-sim=yes', '--cache-sim=yes',
                            '--dump-instr=yes', '--collect-jumps=yes',
                            '--callgrind-out-file=' + str(raw), executable, count, mode, 1],
                           env={**os.environ, 'LD_BIND_NOW': '1'})
            digest = int(text.split()[0])
            if digest != model(count, mode)[0]:
                raise ValueError((kind, count, mode, layout, arm, digest))
            events = event_totals(raw.read_text().splitlines())
            if not events['Ir']:
                raise ValueError(f'{symbol} did not execute under Callgrind')
            rows.append(dict(kind=kind, count=count, mode=mode, layout=layout, arm=arm,
                             symbol=symbol, digest=digest, events=events))
    return rows
